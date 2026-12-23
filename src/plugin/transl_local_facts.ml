(* The local facts: what the hypotheses of the goal's context state of
   themselves, by the inverses of their families at the given indices. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Hh_term
open Transl_state
open Transl_structural
open Transl_inverse

(******************************************************************************)
(* The hypotheses of the goal's context *)

(* The hypotheses whose translations may state local facts, each with its
   position in the context. *)
let local_hypotheses : (string, int) Hashtbl.t = Hashtbl.create 16

(* The unconditional equalities among the registered hypotheses
   ([context_equalities]), collected on demand. *)
let local_equalities : (string * coqterm * coqterm) list option ref =
  ref None

(* Makes [names], outermost first, the hypotheses of the goal's context whose
   translations may state local facts. *)
let set_local_hypotheses names =
  Hashtbl.clear local_hypotheses;
  List.iteri (fun i name -> Hashtbl.add local_hypotheses name i) names;
  local_equalities := None

let is_local_hypothesis name = Hashtbl.mem local_hypotheses name

(* The registered hypotheses in the order of their registration. *)
let registered_hypotheses () =
  List.map snd
    (List.sort compare
       (Hashtbl.fold (fun name position acc -> (position, name) :: acc)
          local_hypotheses []))

(* Whether [name] is a local assumption of the goal's context: a registered
   hypothesis whose raw definition is opaque (a local definition is
   transparent). *)
let local_assumption name =
  is_local_hypothesis name &&
    match Defhash.source name with
    | Some (_, opaque, _, _, _) -> opaque
    | None -> false

(* The equality [(name, s, t)] that the registered hypothesis [name] states
   where it is a local assumption whose type is [@eq A s t] with [A] at a
   data position as written; [s] and [t] are the sides the translation
   reads.  The raw type is read first, so that no declaration is converted
   for another hypothesis. *)
let local_equality name =
  match Defhash.source name with
  | Some (_, true, _, ty, _) ->
     begin match
       Option.map index_position
         (Coq_convert.equality_carrier (peek_hhterm ty))
     with
     | Some Data_position ->
        begin match coqdef_type (Defhash.find name) with
        | Equal (s, t) -> Some (name, s, t)
        | _ -> None
        end
     | Some (Type_index | Not_stable) | None -> None
     end
  | _ -> None

(* The unconditional equalities of the goal's context: those of the
   registered hypotheses ([local_equality]), in the order of their
   registration, collected once for the hypotheses registered. *)
let context_equalities () =
  match !local_equalities with
  | Some equalities -> equalities
  | None ->
     let equalities =
       List.filter_map local_equality (registered_hypotheses ())
     in
     local_equalities := Some equalities;
     equalities

(******************************************************************************)
(* The local fact of a hypothesis *)

(* The family of the type [ty] of the hypothesis [name] where its
   translation states a local fact: its name, constructors, number of
   parameters, arity, whether it is a data family, and the parameters and
   indices of [ty]; [None] otherwise, decided before anything is
   translated.  It needs a local assumption at a saturated occurrence
   [I p u] within [optional_scope] whose inverse states something of its
   constructors, an informative index at a type to come with one at a data
   position, and a family with no informative index to have one
   constructor: there is no index to specialize at, and for one constructor
   the inverse is the full fact. *)
let local_fact_family name ty =
  if not (!opt_local_facts && local_assumption name) then None
  else
    match Coq_erasure.saturated_occurrence ty with
    | None -> None
    | Some (indname, params, indices) ->
       match Coq_erasure.get_inductive indname with
       | Some (constrs, params_num, arity, _)
            when optional_scope [] indname params ->
          let args = Coq_typing.get_type_args arity in
          let data = not (Coq_typing.check_type_target_is_prop arity) in
          if List.length args <> Coq_erasure.telescope_length arity ||
               not data && args = []
          then
            None
          else
            let positions = informative_positions args params_num in
            if List.mem Type_index positions &&
                 not (List.mem Data_position positions) ||
               positions = [] && List.compare_length_with constrs 1 <> 0
            then
              None
            else
              Some (indname, constrs, params_num, arity, data, params, indices)
       | _ -> None

(* The formula of the typing axiom [$_typeof_<n>] of [n] at [ty], or [None].
   It is translated on trial and retracted with its lifts and cache entries,
   since the axiom belongs to the bundle of [n]. *)
let typing_formula n ty =
  let (((), axioms), settle) = trial (fun () -> add_typing_axiom n ty) in
  settle false;
  List.assoc_opt (Atp_names.typeof_name n) (axioms [])

(* The typing axioms of the hypotheses among the solutions [solved], each
   once; a guard at such a solution is stated by the problem already.
   [None] where [charge] refuses the nodes of a type. *)
let stated_typings ~charge solved =
  List.fold_left
    (fun stated n ->
       Option.bind stated (fun stated ->
         let ty = coqdef_type (Defhash.find n) in
         if charge (term_size ty) then
           match typing_formula n ty with
           | Some typing -> Some (typing :: stated)
           | None -> Some stated
         else
           None))
    (Some [])
    (Hhlib.sort_uniq String.compare
       (List.filter_map
          (fun (_, p) ->
             match Spec_rules.term_of_pat p with
             | Const n when is_local_hypothesis n && Defhash.mem n ->
                Some n
             | _ -> None)
          solved))

(* The work of reading the declarations of a local fact: the nodes of the
   declared types of the constructors [constrs] and of the terms
   [terms]. *)
let declaration_nodes constrs terms =
  List.fold_left (fun nodes t -> nodes + term_size t)
    (List.fold_left
       (fun nodes c -> nodes + term_size (coqdef_type (Defhash.find c)))
       0 constrs)
    terms

(* The node of a layer of a local fact ([Spec_rules.layer]): the family of
   its template and the solutions of the matches of its survivors. *)
type fact_node = {
  fn_family : string;
  fn_solved : (string * Spec_rules.pat) list;
}

(* The template of a family of the mutual block of a hypothesis at its
   parameters, with whether it is a data family, built on trial within the
   hypothesis's trial and kept or dropped with the fact. *)
type sibling_trial = {
  sb_family : string;
  sb_template : (bool * Spec_rules.template) option;
  sb_axioms : fol_axioms -> fol_axioms;
  sb_settle : bool -> unit;
}

(* What the hypothesis [name] of the family [indname] states of itself at
   [params] and [indices] ([Spec_rules.local_fact]), with the layers of its
   chain and the axioms of its translation.  The template is the inverse of
   [indname] at [params], and the targets are the patterns of the
   informative indices, read as constructor result indices are; the sides
   of [equalities] are read the same way within the hypothesis's trial, so
   that a discarded trial leaves nothing.  A layer's subject is [name] at
   the first layer, else the entry's field or its solution.  A recursive
   layer takes its family's template, refreshed, once its work is charged;
   the template of another family of the block is built on trial once, at
   [params] and within [optional_scope].  An entry whose index patterns are
   not one per informative formal gets no layer, as a formal of type
   [A : Type] may hold a proof.  A refused charge at the first layer gives
   no fact, at a later one no layer. *)
let local_fact_build name ~charge ~data ~equalities indname arity params_num
      params indices =
  let open Spec_rules in
  let read = pat_of [] ~varying:[] ~vars:[] in
  inverse_template indname params >>= function
  | None -> internal_error ("no template of " ^ indname)
  | Some tm ->
     let index_formals =
       Coq_erasure.index_formals_of (Coq_typing.get_type_args arity) params
         params_num
     in
     let indices =
       Coq_erasure.read_occurrence [] index_formals indices
     in
     mapM read
       (List.filter_map
          (function (Informative _, index) -> Some index | (Proof _, _) -> None)
          (List.combine tm.tm_formals indices))
     >>= fun targets ->
     mapM
       (fun (e, s, t) ->
          read s >>= fun l -> read t >>= fun r -> return (e, l, r))
       equalities
     >>= fun local_eqs ->
     let local_eqs = prepare_local_equalities local_eqs in
     (* the layer of the template [tm] of [family], data with [data], at
        [targets] with the subject that [subject] gives, [tm] taken with
        fresh fields where [fresh]; [None] where its work is refused, which
        is charged before anything of the layer is made *)
     let layer_at family tm ~fresh ~data ~subject ~targets =
       if not (charge (visit_work tm ~local_eqs ~targets)) then None
       else
         let tm = if fresh then refresh_template tm else tm in
         let (alt_subject, at_subject) =
           match tm.tm_subject, subject () with
           | Some x, Some s when data -> (Some x, simple_subst x s)
           | _ -> (None, Fun.id)
         in
         let trials =
           List.map
             (fun br ->
                let br = branch_at_targets tm ~targets br in
                (br, match_indices ~local_eqs ~targets br))
             tm.tm_branches
         in
         let survivors =
           List.filter_map
             (fun (br, (matched, _)) ->
                Option.map
                  (fun (solved, residual) ->
                     let alt =
                       alternative ~subject:alt_subject br solved residual
                     in
                     ({ alt with
                        alt_equations = List.map at_subject alt.alt_equations },
                      simplifies ~targets br solved residual, solved))
                  matched)
             trials
         in
         let solved =
           List.concat_map (fun (_, _, solved) -> solved) survivors
         in
         Option.map
           (fun stated ->
              { ly_node = { fn_family = family; fn_solved = solved };
                ly_targets = targets;
                ly_constructors = List.length tm.tm_branches;
                ly_stated = stated;
                ly_survivors =
                  List.map (fun (alt, simplified, _) -> (alt, simplified))
                    survivors;
                ly_used = List.map (fun (_, (_, used)) -> used) trials })
           (stated_typings ~charge solved)
     in
     let siblings = ref [] in
     (* the template of the family [family] of the block, with whether it is
        a data family; [Error ()] where the work of its declarations is
        refused *)
     let template_of family =
       if family = indname then Ok (Some (data, tm))
       else
         match List.find_opt (fun sb -> sb.sb_family = family) !siblings with
         | Some sb -> Ok sb.sb_template
         | None ->
            match Coq_erasure.get_inductive family with
            | Some (constrs, _, sibling_arity, _)
                 when optional_scope [] family params ->
               if not (charge (declaration_nodes constrs params)) then
                 Error ()
               else begin
                 let ((sibling, axioms), settle) =
                   trial (fun () -> inverse_template family params)
                 in
                 let sibling_data =
                   not (Coq_typing.check_type_target_is_prop sibling_arity)
                 in
                 let sb =
                   { sb_family = family;
                     sb_template =
                       Option.map (fun tm -> (sibling_data, tm)) sibling;
                     sb_axioms = axioms; sb_settle = settle }
                 in
                 siblings := sb :: !siblings;
                 Ok sb.sb_template
               end
            | _ -> Ok None
     in
     let offer node re =
       match template_of re.re_family, re.re_indices with
       | Error (), _ -> Refused
       | Ok None, _ | _, None -> No_layer
       | Ok (Some (_, tm)), Some targets
            when List.compare_lengths targets
                   (informative_names tm.tm_formals) <> 0 ->
          No_layer
       | Ok (Some (data, tm)), Some targets ->
          let subject () =
            Option.map
              (fun y ->
                 match List.assoc_opt y node.fn_solved with
                 | Some p -> term_of_pat p
                 | None -> Var y)
              re.re_subject
          in
          match layer_at re.re_family tm ~fresh:true ~data ~subject ~targets
          with
          | Some layer -> Layer layer
          | None -> Refused
     in
     let chain =
       match
         layer_at indname tm ~fresh:false ~data
           ~subject:(fun () -> Some (Const name)) ~targets
       with
       | None -> { lc_fact = None; lc_layers = []; lc_equalities = [] }
       | Some root ->
          local_fact
            ~inverse_clauses:
              (clause_estimate (inverse_rule tm (inverse_alternatives tm)))
            ~local_eqs offer root
     in
     (* the templates of the other families, the last built first: those
        built after the last one a layer of the fact is matched at are
        dropped, in that order *)
     let rec kept = function
       | sb :: earlier
            when not (List.exists
                        (fun l -> l.ly_node.fn_family = sb.sb_family)
                        chain.lc_layers) ->
          sb.sb_settle false;
          kept earlier
       | siblings -> siblings
     in
     List.fold_left
       (fun m sb ->
          sb.sb_settle true;
          m >>= fun () -> ((), sb.sb_axioms))
       (return ()) (List.rev (kept !siblings))
     >>= fun () ->
     return chain

(* The local fact [$_hinv_<name>$<indname>$<e1>...$<en>] of the hypothesis
   [name] of type [ty], where [local_fact_family] admits it: a closed
   formula, [e1 ... en] the context equalities its layers consulted.  The
   equalities are collected outside any trial, since that converts
   declarations and translates nothing.  The work of reading the
   declarations is charged before anything is built.  The fact is built on
   trial and committed with its axioms; where there is none the trial is
   discarded, with its lifts, cache entries and lift dependencies
   retracted, so that later translations are as with the switch unset. *)
let add_local_fact name ty =
  match local_fact_family name ty with
  | None -> return ()
  | Some (indname, constrs, params_num, arity, data, params, indices) ->
     let equalities = context_equalities () in
     let work = ref 0 in
     let charge nodes =
       work := !work + nodes;
       !work <= opt_spec_hyp_work
     in
     let declarations =
       declaration_nodes constrs
         (params @ indices
          @ List.concat_map (fun (_, s, t) -> [s; t]) equalities)
     in
     if not (charge declarations) then
       return ()
     else begin
       let ((chain, axioms), settle) =
         trial (fun () ->
           local_fact_build name ~charge ~data ~equalities indname arity
             params_num params indices)
       in
       settle (Option.has_some chain.Spec_rules.lc_fact);
       match chain.lc_fact with
       | Some fm ->
          (chain, axioms) >>= fun _ ->
          add_axiom
            (mk_axiom
               (Atp_names.hinv_name
                  { Atp_names.hinv_owner = name; hinv_ind = indname;
                    hinv_eqs = chain.lc_equalities })
               fm)
       | None -> return ()
     end

(******************************************************************************)
(* Repeated local facts *)

(* The local fact of the registered proof hypothesis [owner] in its bundle,
   with the position of [owner] in the context.  A bundle holds at most one
   local fact, its owner's: [add_local_fact] runs only from
   [Coq_transl.add_def_axioms] for the same name, and the bundles
   [Coq_transl.translate] composes in are those of membership definitions,
   which have none. *)
let proof_fact (owner, bundle) =
  if is_local_hypothesis owner then
    Option.bind
      (List.find_opt (fun (axiom, _) -> Atp_names.is_hinv_name axiom) bundle)
      (fun fact ->
         if coqdef_sort (Defhash.find owner) = SortProp then
           Some (Hashtbl.find local_hypotheses owner, fact)
         else None)
  else None

(* The bundles [bundles] without the local facts of the proof hypotheses
   that repeat the fact of a proof hypothesis earlier in the order of
   registration, up to the names of the bound variables.  [Coq_transl.Axhash]
   is not changed. *)
let without_repeated_facts bundles =
  match List.filter_map proof_fact bundles with
  | [] | [_] -> bundles
  | facts ->
     let (_, repeated) =
       List.fold_left
         (fun (seen, repeated) (_, (axiom, fm)) ->
            let (_, canonical, _) = Hashing.canonical [] fm in
            if List.mem canonical seen then (seen, axiom :: repeated)
            else (canonical :: seen, repeated))
         ([], []) (List.sort (fun (p, _) (q, _) -> compare p q) facts)
     in
     List.map
       (fun (owner, bundle) ->
          (owner,
           List.filter (fun (axiom, _) -> not (List.mem axiom repeated))
             bundle))
       bundles
