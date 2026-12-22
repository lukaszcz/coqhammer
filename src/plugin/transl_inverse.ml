(* The inversion axioms of an inductive family: the template of its inverse,
   the generic inverse, the cover and the rules at its patterns. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Transl_state
open Transl_terms
open Transl_structural

(******************************************************************************)
(* Guards of the inversion axioms *)

(* The variables of the indices of [ty] in [ctx] that solve a constructor
   argument of the expansion of the guard at [ty]; the expansion states such
   an argument by the index, with no guard of its own. *)
let solving_index_vars ctx ty =
  let (indices, positions) =
    match expanded_occurrence ctx ty with
    | Some (_, _, indices, _, lazy (Coq_erasure.CEnum enum)) ->
       (indices,
        List.concat_map
          (fun ctor -> List.map snd ctor.Coq_erasure.enum_solved)
          enum.Coq_erasure.enum_constructors)
    | Some (_, _, indices, _, lazy (Coq_erasure.CSubset { solved; _ })) ->
       (indices, List.map snd solved)
    | Some (_, _, _, _, lazy (Coq_erasure.CEmpty | Coq_erasure.CPropSingleton |
                              Coq_erasure.CRegular))
    | None ->
       ([], [])
  in
  List.concat_map
    (fun pos -> get_free_varnames (List.nth indices pos)) positions

(* Whether Hammer InversionGuardOmission is in force: it omits guards only
   with dependent types. *)
let inversion_omits_guards () =
  !opt_inversion_guard_omission && opt_dependent_types

(* Whether an inversion axiom in [ctx] over [vars], the subject last, states
   the guard of the informative variable [name].  With guard omission only
   the subject's and those of the indices that solve an argument of the
   expansion of the subject's guard: the consequent states the guard of that
   argument, so without the index's guard the axiom would derive it of every
   object. *)
let inversion_keeps_guard ctx vars =
  if inversion_omits_guards () then
    let kept =
      match List.rev vars with
      | (subject, subject_ty) :: _ ->
         subject :: solving_index_vars ctx subject_ty
      | [] -> []
    in
    fun name -> List.mem name kept
  else
    fun _ -> true

(******************************************************************************)
(* The template of a family's inverse *)

(* [declaration_template] by inductive name: the template, the axioms of its
   translation, and the inductives whose structural theory that translation
   collected, which every use delivers again. *)
let declaration_templates :
      (string,
       Spec_rules.template option * (fol_axioms -> fol_axioms) * string list)
        Hashtbl.t =
  Hashtbl.create 64

(* How the arguments [retained] of the translation of an application line
   up with its arguments, given which are informative ([mask]).  The
   translation drops a proof that is a variable and keeps one that is a
   constant or a lemma application, so the arguments are attributed only
   where the count of [retained] leaves no choice: [Dropped] when it has one
   argument per informative one, [Kept] when it has one per argument.
   [aligned] has [None] for a proof.  Any other count is [Unattributed]. *)
type alignment =
  | Dropped of coqterm option list
  | Kept of coqterm option list
  | Unattributed

let align_arguments mask retained =
  let informative = List.length (List.filter Fun.id mask)
  and retained_num = List.length retained
  and args_num = List.length mask
  in
  if retained_num = informative then
    let rec dropped mask retained =
      match mask, retained with
      | true :: mask', tr :: retained' -> Some tr :: dropped mask' retained'
      | false :: mask', _ -> None :: dropped mask' retained
      | _ -> []
    in
    Dropped (dropped mask retained)
  else if retained_num = args_num then
    Kept
      (List.map2
         (fun is_informative tr -> if is_informative then Some tr else None)
         mask retained)
  else
    Unattributed

(* The pattern of the term [t] of [ctx], translated to [tr], with [vars] as
   pattern variables.  A constructor application is a [PCtor] only when the
   mask of its fields is fixed at every instance of [varying] and its
   translation drops every proof argument; any other term is stuck. *)
let rec read_pat ctx ~varying vars t tr =
  match t, tr with
  | Var x, Var x' when x = x' && List.mem x vars -> Spec_rules.PVar x
  | _ ->
     match constructor_pattern ctx ~varying vars t tr with
     | Some p -> p
     | None -> Spec_rules.PStuck tr

and constructor_pattern ctx ~varying vars t tr =
  match flatten_app t, flatten_app tr with
  | (Const d, args), (Const d', retained) when d = d' ->
     begin match
       Coq_erasure.constructor_argument_mask ~varying ctx d args
     with
     | Some (params_num, mask) ->
        begin match align_arguments mask retained with
        | Dropped aligned ->
           let fields =
             List.filter_map
               (fun (arg, tr) ->
                  Option.map (read_pat ctx ~varying vars arg) tr)
               (Hhlib.drop params_num (List.combine args aligned))
           in
           Some
             (Spec_rules.PCtor
                (d, List.filter_map Fun.id (Hhlib.take params_num aligned),
                 fields))
        | Kept _ | Unattributed -> None
        end
     | None -> None
     end
  | _ -> None

(* [read_pat] of [t], translated once as an equation of the inverse
   translates it, with the axioms of that translation. *)
let pat_of ctx ~varying ~vars t =
  convert_term ctx t >>= fun tr ->
  return (read_pat ctx ~varying vars t tr)

(* The first family of the mutual block [block] that [ty] names outside the
   types of its proof casts, which the translation erases; nothing is
   unfolded. *)
let named_family block ty =
  let erased =
    map_coqterm
      (fun _ t ->
         match t with Cast (Const "$Proof", _) -> Const "$Proof" | _ -> t)
      ty
  in
  List.find_opt (fun f -> term_mentions_const [f] erased)
    (Lazy.force block)

(* Whether [ts] and [us] of [ctx] are, position by position, equal up to the
   names of their bound variables, as they may differ in a constructor
   telescope read with refreshed binders ([Transl_case.constructor_formals]). *)
let same_up_to_binders ctx ts us =
  List.equal (=) ts us ||
  let slice = Coq_erasure.context_slice ctx (ts @ us) in
  let canonical t =
    let (_, t, _) = Hashing.canonical slice t in
    t
  in
  List.equal (fun t u -> canonical t = canonical u) ts us

(* The recursive entries ([Spec_rules.recursive_entry]) of the field
   [subject], or of a payload when it is [None], of type [ty] in [ctx] and
   translated to [translated], in a branch of the inverse of a family at
   [params] whose earlier informative fields are [vars]: one entry where
   [ty] names a family [F] of its mutual block [block] or [translated] is
   the atom of [F], and none otherwise.  The entry is known only where
   [translated] is that atom, [ty] an application of [F] and their arguments
   attributed ([align_arguments]); its index patterns are then read with
   [vars] as variables and its parameters compared with [params].  A
   family nested in another type, under a binder or behind a definition
   gives an entry with nothing known. *)
let recursive_entries block ctx vars params subject ty translated =
  let atom =
    match subject, translated with
    | Some x, App (App (Const "$HasType", Var x'), atom) when x = x' ->
       Some atom
    | Some _, _ -> None
    | None, atom -> Some atom
  in
  let entry family same_params indices =
    [{ Spec_rules.re_family = family; re_subject = subject;
       re_same_params = same_params; re_indices = indices }]
  in
  match Option.map flatten_app atom with
  | Some (Const family, retained)
       when List.mem family (Lazy.force block) ->
     let entry = entry family in
     let unknown = entry false None in
     begin match flatten_app ty, Coq_erasure.get_inductive family with
     | (Const f, args), Some (_, params_num, _, _) when f = family ->
        begin match Coq_erasure.family_argument_mask ctx family args with
        | None -> unknown
        | Some mask ->
           begin match align_arguments mask retained with
           | Dropped aligned | Kept aligned ->
              entry
                (same_up_to_binders ctx (Hhlib.take params_num args) params)
                (Some
                   (List.filter_map
                      (fun (index, tr) ->
                         Option.map (read_pat ctx ~varying:vars vars index) tr)
                      (Hhlib.drop params_num (List.combine args aligned))))
           | Unattributed -> unknown
           end
        end
     | _ -> unknown
     end
  | _ ->
     match named_family block ty with
     | Some family -> entry family false None
     | None -> []

(* The branch of the constructor [cname] in the template of a family of the
   mutual block [block] in [ctx], from the instantiated [fields] and index [patterns] of its
   reading.  Each field is classified, guarded and substituted away as
   [convert_quant] does for an existential; then the informative index
   patterns are translated, the last first, and the spine, in the order of
   the equations of the inverse. *)
let template_branch block ctx ~data ~index_mask params
      (cname, (patterns, fields)) =
  let spine =
    if data then Some (mk_long_app (Const cname) (params @ mk_vars fields))
    else None
  in
  let rec walk ctx fields patterns spine items vars recursive =
    match fields with
    | (name, ty) :: fields' ->
       if Coq_typing.check_prop ctx ty then
         prop_to_formula ctx ty >>= fun prop ->
         let entries =
           recursive_entries block ctx vars params None ty prop
         in
         let sub = subst_proof name ty in
         walk ctx (List.map (fun (x, t) -> (x, sub t)) fields')
           (List.map sub patterns) (Option.map sub spine)
           (Spec_rules.Payload prop :: items) vars
           (List.rev entries @ recursive)
       else
         let ctx = (name, ty) :: ctx in
         make_guard ctx ty (Var name) >>= fun guard ->
         let entries =
           recursive_entries block ctx vars params (Some name) ty guard
         in
         walk ctx fields' patterns spine
           (Spec_rules.Field (name, guard) :: items) (name :: vars)
           (List.rev entries @ recursive)
    | [] ->
       let selected = CList.filter_with index_mask patterns in
       mapM (pat_of ctx ~varying:vars ~vars) (List.rev selected)
       >>= fun indices ->
       begin match spine with
       | Some tm -> convert_term ctx tm >>= fun tm -> return (Some tm)
       | None -> return None
       end >>= fun spine ->
       return
         { Spec_rules.br_ctor = cname; br_telescope = List.rev items;
           br_indices = List.rev indices; br_spine = spine;
           br_recursive = List.rev recursive }
  in
  walk ctx fields patterns spine [] [] []

(* The template of the inverse of a family, built in two stages: the first
   decides the flags and draws the variables, and [ts_build] builds the
   template from them, with no branch or with every branch.  [ts_build] is
   run once, since it reuses the names the first stage drew. *)
type template_stages = {
  ts_data : bool;
  ts_empty : bool;
  ts_nullary : bool;
  ts_build : branches:bool -> Spec_rules.template axioms_monad;
}

(* The stages of the template of the inverse of [indname] at the
   instance that [instance params_num args] gives from the refreshed arity
   telescope [args], or [None] where no inverse is emitted: a constructor of
   [indname] is missing, [indname] is a data family that is a subset at the
   declaration, or its arity does not unfold to a sort.  The outer part
   states the formals and the subject as [inverse_antecedent] does.
   Without ClosureGuards a proof variable is a premise substituted by proof
   casts, made in two rounds (the constructor readings take both, the outer
   part the second), and an informative one has the guard that
   [inversion_keeps_guard] keeps.  Fresh identifiers are drawn for the
   telescope, the subject, the readings and the casts before any
   translation. *)
let template_stages indname instance =
  match Coq_erasure.get_inductive indname with
  | None -> internal_error ("no inductive declaration of " ^ indname)
  | Some (constrs, params_num, indtype, _) ->
     let data = not (Coq_typing.check_type_target_is_prop indtype) in
     if not (Coq_erasure.complete_inductive constrs) ||
          (data &&
             skip_refinement_decl_axioms indname)
     then
       None
     else
       let (target, args) = Coq_typing.destruct_type indtype in
       if not (Coq_erasure.is_sort target) then None else
       let vname = "X" ^ unique_id () in
       let (param_formals, params, formals) = instance params_num args in
       let vty = mk_long_app (Const indname) (params @ mk_vars formals) in
       let vars = param_formals @ formals @ [(vname, vty)] in
       let outer = List.rev vars in
       let build ~branches =
         let block = lazy (Coq_erasure.mutual_block indname) in
         let readings =
           List.map
             (fun cname ->
                (cname,
                 Coq_erasure.constructor_index_data params params_num cname))
             (if branches then constrs else [])
         in
         let index_mask =
           Coq_erasure.informative_index_mask (List.rev param_formals) formals
         in
         (* each variable with whether it is a proof *)
         let rec classify prefix = function
           | [] -> []
           | (name, ty) :: rest ->
              (name, ty, Coq_typing.check_prop prefix ty)
              :: classify ((name, ty) :: prefix) rest
         in
         let classified = classify [] vars in
         let proof_casts () =
           List.fold_left
             (fun sub (name, ty, proof) ->
                if proof then
                  let cast = subst_proof name ty in
                  fun tm -> cast (sub tm)
                else
                  sub)
             Fun.id classified
         in
         begin
           if !opt_closure_guards then
             binder_guards [] vars >>= fun (guards, _) ->
             return
               (Fun.id,
                List.map2
                  (fun (name, _, proof) (_, guard) ->
                     if proof then Spec_rules.Proof (name, guard)
                     else Spec_rules.Informative (name, Some guard))
                  classified guards)
           else
             let keeps_guard = inversion_keeps_guard outer vars in
             let body_casts = proof_casts () in
             let outer_casts = proof_casts () in
             mapM
               (fun (name, ty, proof) ->
                  let ty = outer_casts ty in
                  if proof then
                    prop_to_formula outer ty >>= fun premise ->
                    return (Spec_rules.Proof (name, premise))
                  else if keeps_guard name then
                    make_guard outer ty (Var name) >>= fun guard ->
                    return (Spec_rules.Informative (name, Some guard))
                  else
                    return (Spec_rules.Informative (name, None)))
               classified >>= fun translated ->
             return ((fun tm -> outer_casts (body_casts tm)), translated)
         end >>= fun (sub, translated) ->
         let readings =
           List.map
             (fun (cname, (patterns, fields)) ->
                (cname,
                 (List.map sub patterns,
                  List.map (fun (x, ty) -> (x, sub ty)) fields)))
             readings
         in
         mapM
           (template_branch block outer ~data ~index_mask
              (List.map sub params))
           readings >>= fun tm_branches ->
         let nparams = List.length param_formals in
         let (tm_subject, tm_atom) =
           match List.rev translated with
           | Spec_rules.Informative (x, Some guard) :: _ -> (Some x, guard)
           | Spec_rules.Proof (x, atom) :: _ ->
              ((if !opt_closure_guards then Some x else None), atom)
           | _ -> internal_error ("no guard of the subject of " ^ indname)
         in
         return
           { Spec_rules.tm_params = Hhlib.take nparams translated;
             tm_formals =
               Hhlib.take (List.length formals)
                 (Hhlib.drop nparams translated);
             tm_subject; tm_atom; tm_branches }
       in
       Some { ts_data = data; ts_empty = constrs = []; ts_nullary = args = [];
              ts_build = build }

(* The template of the inverse of [indname] at the instance that [instance]
   gives, with the branches of all its constructors ([template_stages]). *)
let make_template indname instance =
  match template_stages indname instance with
  | Some stages ->
     stages.ts_build ~branches:true >>= fun template ->
     return (Some template)
  | None -> return None

(* The template of the inverse of [indname] at the closed parameters
   [params], with no [tm_params] ([make_template]).  A family with no
   constructor has one with no branch, and [eq] has one, though neither
   has an inverse. *)
let inverse_template indname params =
  make_template indname
    (fun params_num args ->
       ([], params, Coq_erasure.index_formals_of args params params_num))

(* The instance of a declaration's template: the declaration's own
   parameters. *)
let declaration_instance params_num args =
  let param_formals = Hhlib.take params_num args in
  (param_formals, mk_vars param_formals, Hhlib.drop params_num args)

(* [declaration_template indname], with the template built by [make ()]
   where [declaration_templates] has none. *)
let cached_template indname make =
  cached declaration_templates (Option.map Spec_rules.refresh_template)
    indname make

(* The template of the inverse of [indname] at its own parameters, built
   once; a later use is refreshed, so that no two formulas share a binder
   name. *)
let declaration_template indname =
  cached_template indname (fun () ->
    make_template indname declaration_instance)

(* Whether the generic inverse of [indname], [Prop]-sorted with [prop], is
   switched on: inversion axioms are on for its sort and it is not [eq].
   The callers check that every constructor is declared and that a data
   family is not a subset at the declaration. *)
let inversion_switched_on indname ~prop =
  if prop then
    opt_prop_inversion_axioms &&
      indname <> Hhutils.lib_ref_name "core.eq.type"
  else
    opt_inversion_axioms

(* Whether the cover and the local facts may be derived from the inverse of
   [indname] at [params] in [ctx]: for a data family regular at [params]
   and not a subset at the declaration, or a [Prop]-sorted family with an
   inverse that has a branch. *)
let optional_scope ctx indname params =
  match Coq_erasure.get_inductive indname with
  | Some (constrs, _, indtype, _) when Coq_erasure.complete_inductive constrs ->
     if Coq_typing.check_type_target_is_prop indtype then
       inversion_switched_on indname ~prop:true && constrs <> []
     else
       inversion_switched_on indname ~prop:false &&
       not (skip_refinement_decl_axioms indname) &&
       fst (Coq_erasure.classify_tagged ctx indname params) =
         Coq_erasure.TRegular
  | _ -> false

(******************************************************************************)
(* The generic inverse *)

(* The antecedent of the generic inverse of the template [tm] over [body].
   Without Hammer ClosureGuards every informative variable, the subject
   last, is quantified over the premises and guards the template states;
   with it each variable is quantified in turn over its guard. *)
let inverse_antecedent tm body =
  let open Spec_rules in
  let variables =
    List.map
      (function
       | Informative (x, guard) -> (Some x, guard)
       | Proof (x, premise) ->
          ((if !opt_closure_guards then Some x else None), Some premise))
      (tm.tm_params @ tm.tm_formals)
  in
  if !opt_closure_guards then
    List.fold_right
      (fun variable body ->
         match variable with
         | (Some x, Some guard) -> mk_forall x type_any (mk_impl guard body)
         | _ -> internal_error "a variable of an inverse with no guard")
      variables
      (match tm.tm_subject with
       | Some x -> mk_forall x type_any body
       | None -> internal_error "an inverse with no subject")
  else
    mk_long_forall
      (List.filter_map
         (fun (x, _) -> Option.map (fun x -> (x, type_any)) x)
         (variables @ [(tm.tm_subject, None)]))
      (List.fold_right mk_impl (List.filter_map snd variables) body)

(* The match of the index patterns of the branch [br] of [tm] at its
   informative index formals: with [simplify] that of
   [Spec_rules.match_indices], otherwise every index equation a residual.
   No pattern is a bare formal, as a constructor's index mentions only the
   parameters and its fields, and a translated term is compared only as a
   whole; so a bare unsolved field is solved by the formal and any other
   pattern is a residual, and no clash occurs.  A data family states the
   index equations only with [opt_precise_inversion]. *)
let root_match ~simplify tm br =
  let open Spec_rules in
  let targets = List.map (fun x -> PVar x) (informative_names tm.tm_formals) in
  if not (opt_precise_inversion || br.br_spine = None) then
    ([], [])
  else if simplify then
    match match_indices ~local_eqs:no_local_equalities ~targets br with
    | (Some (solved, residual), _) -> (solved, residual)
    | (None, _) ->
       internal_error ("a clash of " ^ br.br_ctor ^ " at its formals")
  else
    ([], List.combine targets br.br_indices)

(* The alternatives of the generic inverse of the template [tm], one per
   branch in constructor order, at the matches of [root_match]: with Hammer
   InversionSimplification the bare fields solved, and otherwise each a
   witness with the index equations of the last position first. *)
let inverse_alternatives tm =
  List.map
    (fun br ->
       let (solved, residual) =
         root_match ~simplify:!opt_inversion_simplification tm br
       in
       Spec_rules.alternative ~subject:tm.Spec_rules.tm_subject br solved
         residual)
    tm.Spec_rules.tm_branches

(* The rule of the generic inverse of the template [tm] with the
   alternatives [alternatives]: their disjunction under the antecedent of
   the inverse ([inverse_antecedent]). *)
let inverse_rule tm alternatives =
  Spec_rules.rule ~outer:(inverse_antecedent tm) ~atom:tm.Spec_rules.tm_atom
    (Spec_rules.inverse_consequent alternatives)

(* Whether the generic inverse of the family of the stages [stages] states
   nothing of its constructors, read from the first stage: a [Prop]-sorted
   family with no parameter and no index, whose inverse is built from the
   outer part alone ([add_inversion_axioms]). *)
let inverse_states_nothing stages = not stages.ts_data && stages.ts_nullary

(* The formula of the generic inverse from its template [tm]: one empty
   alternative where [inverse_states_nothing], and otherwise those of the
   branches. *)
let inverse_formula stages tm =
  inverse_rule tm
    (if inverse_states_nothing stages then
       [{ Spec_rules.alt_links = []; alt_equations = []; alt_recursive = [] }]
     else
       inverse_alternatives tm)

(******************************************************************************)
(* The cover of a family *)

(* What an informative index position is, by its type at the declaration's
   formal parameters ([index_position]). *)
type index_position = Data_position | Type_index | Not_stable

(* [declaration_cover] by inductive name, kept as the templates are. *)
let declaration_covers :
      (string,
       Spec_rules.candidate Spec_rules.leaf list * (fol_axioms -> fol_axioms)
       * string list)
        Hashtbl.t =
  Hashtbl.create 64

(* The position of an index whose type at the declaration's formal
   parameters is [ty]: a data position where [ty] is a saturated application
   of a data inductive, whose informativeness is then the same at every
   instance of the parameters. *)
let index_position ty =
  if Coq_erasure.is_sort ty then
    Type_index
  else
    match inductive_application ty with
    | Some ((_, _, arity, sort), args)
         when not (Coq_erasure.is_prop_inductive sort arity) &&
                List.length args = Coq_erasure.telescope_length arity ->
       Data_position
    | _ -> Not_stable

(* A node of the cover of a family.  [nd_ctx] binds the declaration's formal
   parameters and the node's variables, proofs included, innermost first;
   [nd_variables] are its variables in context order with what the
   candidate's antecedent states of each; [nd_targets] has one pattern per
   informative index position; [nd_side] tells whether building it, or a
   node above it, added an axiom that the template does not deliver. *)
type cover_node = {
  nd_ctx : coqcontext;
  nd_variables : Spec_rules.formal list;
  nd_targets : Spec_rules.pat list;
  nd_side : bool;
}

(* The constructors of the type [I qs] of the variable [k] of [node], with
   the number of parameters of [I] and [qs], where [k] is at a data position
   of a non-indexed inductive; [None] otherwise.  The constructors are all
   declared: [k] is split only where a target holds a [PCtor] of [I], and
   the declarations only grow until the caches holding the patterns are
   cleared. *)
let split_type node k =
  match List.assoc_opt k node.nd_ctx with
  | Some ty when index_position ty = Data_position ->
     begin match inductive_application ty with
     | Some ((constrs, params_num, _, _), qs)
          when List.length qs = params_num ->
        Some (constrs, params_num, qs)
     | _ -> None
     end
  | _ -> None

(* The child of [node] at its variable [k] for the constructor [cname] of
   its type [I qs] ([split_type]): the fresh fields of [cname] at [qs] take
   the place of [k] in the context, and [cname qs fields] that of [k] in the
   later types; the translated constructor term's pattern replaces [k] in
   the targets, as translation commutes with substitution.  There is a
   child only where that pattern is the constructor over the informative
   fields, and none, with nothing translated, where [cname qs fields] has
   no constructor pattern ([Coq_erasure.constructor_argument_mask]).  With
   [guards] each field and each later variable whose type
   mentions [k] is stated as the generic inverse states a formal; without
   ClosureGuards the proofs are cast, the latest first.  The child is built
   on trial: its cache entries stay, so with the pattern rules set a
   problem can lack a link between lifts that it states without them.  A
   child that added an axiom not in [delivered] is side. *)
let cover_child ~guards ~delivered node k (params_num, qs) cname =
  let open Spec_rules in
  let casting = guards && not !opt_closure_guards in
  let (_, fields) =
    Coq_erasure.constructor_index_data qs params_num cname
  in
  if Coq_erasure.constructor_argument_mask
       ~varying:(informative_names node.nd_variables @ List.map fst fields)
       (List.rev fields @ node.nd_ctx) cname (qs @ mk_vars fields) = None
  then None else
  let ctor = mk_long_app (Const cname) (qs @ mk_vars fields) in
  (* [casts] with the proof [y] of [ty] cast before the proofs it holds *)
  let cast_proof casts y ty =
    if casting then fun tm -> casts (subst_proof y ty tm) else casts
  in
  (* the variable [x] of [ty], bound last in [ctx], as the candidates state
     it, a proof where [proof] *)
  let state ctx casts x ty ~proof =
    if proof then
      begin
        if casting then prop_to_formula ctx (casts ty)
        else make_guard ctx ty (Var x)
      end >>= fun premise ->
      return (Proof (x, premise))
    else
      make_guard ctx (casts ty) (Var x) >>= fun guard ->
      return (Informative (x, Some guard))
  in
  (* the child's context so far, the innermost first, the casts of its
     proofs, the node's variables not met yet, the child's variables and
     its informative fields, the latest first, after the fields [fields] *)
  let rec add_fields (ctx, casts, variables, formals, informative) fields =
    match fields with
    | [] -> return (ctx, casts, variables, formals, informative)
    | (y, ty) :: fields' ->
       let ctx' = (y, ty) :: ctx in
       let proof = Coq_typing.check_prop ctx ty in
       let informative' = if proof then informative else y :: informative in
       begin
         if guards then
           state ctx' casts y ty ~proof >>= fun formal -> return [formal]
         else if proof then return []
         else return [Informative (y, None)]
       end >>= fun formal ->
       add_fields
         (ctx', (if proof then cast_proof casts y ty else casts), variables,
          formal @ formals, informative')
         fields'
  in
  (* the same after the node's context [entries], the outermost first *)
  let rec walk ((ctx, casts, variables, formals, informative) as acc)
      entries =
    match entries with
    | [] -> return acc
    | (x, ty) :: entries' ->
       let (formal, variables') =
         match variables with
         | formal :: rest when formal_name formal = x -> (Some formal, rest)
         | _ -> (None, variables)
       in
       if x = k then
         add_fields (ctx, casts, variables', formals, informative) fields
         >>= fun acc -> walk acc entries'
       else
         let rewritten = var_occurs k ty in
         let ty = if rewritten then substvar k ctor ty else ty in
         let ctx' = (x, ty) :: ctx in
         begin match formal with
         | Some (Informative (_, Some _)) when rewritten ->
            state ctx' casts x ty ~proof:false >>= fun f -> return [f]
         | Some (Proof _) when rewritten ->
            state ctx' casts x ty ~proof:true >>= fun f -> return [f]
         | Some formal -> return [formal]
         | None -> return []
         end >>= fun formal ->
         let proof =
           casting &&
             match formal with
             | [Proof _] -> true
             | [Informative _] -> false
             | _ -> Coq_typing.check_prop ctx ty
         in
         walk
           (ctx', (if proof then cast_proof casts x ty else casts),
            variables', formal @ formals, informative)
           entries'
  in
  let build () =
    walk ([], Fun.id, node.nd_variables, [], []) (List.rev node.nd_ctx)
    >>= fun (ctx, _, _, formals, informative) ->
    let fields = List.rev informative in
    pat_of ctx ~varying:(informative_names formals) ~vars:fields ctor
    >>= fun p ->
    return
      (match p with
       | PCtor (d, _, args)
            when d = cname && args = List.map (fun y -> PVar y) fields ->
          Some
            { nd_ctx = ctx;
              nd_variables = List.rev formals;
              nd_targets = List.map (subst_pat k p) node.nd_targets;
              nd_side = node.nd_side }
       | _ -> None)
  in
  let ((child, axioms), _) =
    speculate_translation (fun () -> Hashing.without_registrations build)
  in
  Option.map
    (fun child ->
       { child with
         nd_side =
           child.nd_side ||
             List.exists (fun (name, _) -> not (delivered name)) (axioms []) })
    child

(* The split of [node] at its variable [k] ([Spec_rules.cover_oracle]):
   [None] where [k] has no type to split, and otherwise a child per
   constructor [c] of its type [I qs], in declaration order.  The work of a
   child is counted in term nodes with nothing translated: the declared type
   of [c], plus [qs] and the types after [k] that mention [k], which are
   summed once per split and charged with every child. *)
let cover_split ~guards ~delivered node k =
  match split_type node k with
  | None -> None
  | Some (constrs, params_num, qs) ->
     let shared =
       lazy
         (let rec rewritten work ctx =
            match ctx with
            | (x, _) :: _ when x = k -> work
            | (_, ty) :: ctx' ->
               rewritten
                 (if var_occurs k ty then work + term_size ty else work) ctx'
            | [] ->
               internal_error
                 ("no variable " ^ k ^ " in the context of a node")
          in
          List.fold_left (fun work q -> work + term_size q)
            (rewritten 0 node.nd_ctx) qs)
     in
     Some
       (Seq.map
          (fun c ->
             { Spec_rules.ch_work =
                 term_size (coqdef_type (Defhash.find c)) + Lazy.force shared;
               ch_build =
                 (fun () ->
                    cover_child ~guards ~delivered node k (params_num, qs) c)
             })
          (List.to_seq constrs))

(* The visit of [node] of the cover of the family of the template [tm],
   whose branches solve [root_solved] fields each at the root.  The
   template is refreshed, so that no two candidates share a name, and put
   at the node; each branch that does not clash at the node's targets
   contributes its alternative.  The candidate is their rule, the negated
   atom where none survives; its consequent states nothing that its
   antecedent states and hoists the conjuncts all alternatives share.  A
   survivor that leaves a residual [k = d(...)] demands a split of [k]. *)
let cover_visit tm root_solved node =
  let open Spec_rules in
  let at =
    template_at_targets (refresh_template tm)
      ~params:(List.map formal_name tm.tm_params)
      ~variables:node.nd_variables ~targets:node.nd_targets
  in
  let premises =
    List.filter_map
      (function Informative (_, guard) -> guard | Proof (_, p) -> Some p)
      (at.tm_params @ at.tm_formals)
  in
  let survivors =
    List.filter_map
      (fun (br, solved_at_root) ->
         Option.map
           (fun (solved, residual) -> (br, solved, residual, solved_at_root))
           (fst
              (match_indices ~local_eqs:no_local_equalities
                 ~targets:node.nd_targets br)))
      (List.combine at.tm_branches root_solved)
  in
  let demands =
    List.concat_map
      (fun (_, _, residual, _) ->
         List.filter_map
           (function (PVar k, PCtor _) -> Some k | _ -> None)
           residual)
      survivors
  in
  let alternatives =
    List.map
      (fun (br, solved, residual, _) ->
         alternative ~subject:at.tm_subject br solved residual)
      survivors
  in
  let consequent = pattern_consequent ~premises alternatives in
  let rule = rule ~outer:(inverse_antecedent at) ~atom:at.tm_atom consequent in
  { vs_demands = Hhlib.sort_uniq String.compare demands;
    vs_size = term_size rule;
    vs_clauses = clause_estimate rule;
    vs_candidate =
      { cd_eliminated =
          List.length tm.tm_branches - List.length survivors;
        cd_solved =
          List.fold_left
            (fun n (_, solved, _, solved_at_root) ->
               n + List.length solved - solved_at_root)
            0 survivors;
        cd_recursive =
          List.concat_map (fun alt -> alt.alt_recursive) alternatives;
        cd_states_nothing = (consequent = Nothing);
        cd_side = node.nd_side;
        cd_rule = rule } }

(* The cover of the family [indname], whose arity telescope is [args],
   walked from the declaration's template at the root under the limits of
   [Coq_transl_opts], relative to the size and clause estimate of the
   generic inverse.  Every candidate is charged, so the cover is the same
   whichever pattern-rule switch is set.  A child is side against the
   axioms of the template.  It is called where [optional_scope] holds and
   the family has an index, so the generic inverse states the
   alternatives of the branches. *)
let make_cover indname args =
  let open Spec_rules in
  let (template, axioms) = declaration_template indname in
  match template with
  | None -> internal_error ("no template of " ^ indname)
  | Some tm ->
     let inverse =
       let fm = inverse_rule tm (inverse_alternatives tm) in
       (term_size fm, clause_estimate fm)
     in
     let names = List.map formal_name (tm.tm_params @ tm.tm_formals) in
     let renaming =
       dsubst (List.map2 (fun (a, _) x -> (a, lazy (Var x))) args names)
     in
     let variables =
       List.filter
         (function Informative _ -> true | Proof _ -> false)
         tm.tm_formals
     in
     let root =
       { nd_ctx =
           List.rev (List.map2 (fun (_, ty) x -> (x, renaming ty)) args names);
         nd_variables = variables;
         nd_targets = List.map (fun f -> PVar (formal_name f)) variables;
         nd_side = false }
     in
     let root_solved =
       List.map
         (fun br -> List.length (fst (root_match ~simplify:true tm br)))
         tm.tm_branches
     in
     let guards = !opt_closure_guards || not (inversion_omits_guards ()) in
     let delivered =
       let names = Hashtbl.create 64 in
       List.iter (fun (name, _) -> Hashtbl.replace names name ()) (axioms []);
       Hashtbl.mem names
     in
     (walk_cover ~inverse
        { co_targets = (fun node -> node.nd_targets);
          co_work =
            (fun node ->
               visit_work tm ~local_eqs:no_local_equalities
                 ~targets:node.nd_targets);
          co_visit = cover_visit tm root_solved;
          co_split = cover_split ~guards ~delivered }
        root,
      axioms)

(* The positions of the informative indices of a family whose arity
   telescope is [args], its [params_num] parameters first, at the
   declaration's formal parameters ([index_position]), in order. *)
let informative_positions args params_num =
  let index_formals = Hhlib.drop params_num args in
  List.map (fun (_, ty) -> index_position ty)
    (CList.filter_with
       (Coq_erasure.informative_index_mask
          (List.rev (Hhlib.take params_num args)) index_formals)
       index_formals)

(* The cover of the family [indname] ([make_cover]), or [None] where
   [optional_scope] does not hold at its formal parameters, it has no index,
   or none of its informative index positions is stable or a type index.
   A cover delivers nothing beyond its template: a child that adds an axiom
   the template does not deliver is side, and the rule of a side node is not
   emitted.  The walk follows only the order of the constructors and of the
   positions, so the cover is a function of the declarations and the
   settings, up to fresh names. *)
let declaration_cover indname =
  match Coq_erasure.get_inductive indname with
  | None -> return None
  | Some (_, params_num, arity, _) ->
     let args = Coq_typing.get_type_args arity in
     let (param_formals, params, index_formals) =
       declaration_instance params_num args
     in
     if not (optional_scope (List.rev param_formals) indname params) then
       return None
     else
       let positions = informative_positions args params_num in
       if index_formals = [] ||
            List.for_all (( = ) Not_stable) positions
       then
         return None
       else
         cached declaration_covers Spec_rules.refresh_cover indname
           (fun () -> make_cover indname args)
         >>= fun cover -> return (Some cover)

(******************************************************************************)
(* The axioms of a family *)

(* The generic inverse [$_inversion_<indname>], assembled from the
   declaration's template; the only inverse of the family whatever the
   setting of Hammer InversionSimplification.  There is none unless every
   constructor is declared: search filters can omit a constructor
   independently of its inductive, and exhaustiveness over a partial list
   of constructors would be unsound.  A family with no constructor has no
   inverse, and a [Prop]-sorted family with no parameter and no index has
   [$True] under its antecedent, built without reading the constructors. *)
let add_inversion_axioms indname =
  debug 2 (fun () -> print_endline ("add_inversion_axioms: " ^ indname));
  let axiom stages tm =
    add_axiom
      (mk_axiom (Atp_names.inversion_name indname) (inverse_formula stages tm))
  in
  match template_stages indname declaration_instance with
  | None | Some { ts_empty = true; _ } -> return ()
  | Some stages when inverse_states_nothing stages ->
     stages.ts_build ~branches:false >>= axiom stages
  | Some stages ->
     cached_template indname (fun () ->
       stages.ts_build ~branches:true >>= fun tm -> return (Some tm))
     >>= function
     | Some tm -> axiom stages tm
     | None -> internal_error ("no template of " ^ indname)

(* The rules at the patterns of the family [indname], [Prop]-sorted or
   data: for each leaf of its cover ([declaration_cover]) whose candidate
   is emitted ([Spec_rules.emission], alike for both kinds of family), the
   axiom [$_inversion_<indname>$<n>] of its rule, [n] the leaf's ordinal.
   The root has no candidate, and a family that has no cover has no rule. *)
let add_pattern_rules indname =
  declaration_cover indname >>= function
  | None -> return ()
  | Some cover ->
     iterM
       (fun lf ->
          match lf.Spec_rules.lf_visit with
          | Some v
               when Spec_rules.emission ~targets:lf.Spec_rules.lf_targets
                      v.Spec_rules.vs_candidate ->
             add_axiom
               (mk_axiom
                  (Atp_names.suffixed (Atp_names.inversion_name indname)
                     (string_of_int lf.Spec_rules.lf_ordinal))
                  v.Spec_rules.vs_candidate.Spec_rules.cd_rule)
          | _ -> return ())
       cover

(* Whether the translation states the rules at the patterns of a family,
   [Prop]-sorted with [prop]: Hammer PredicatePatternRules selects the
   [Prop]-sorted families, and Hammer DataPatternRules the data families. *)
let pattern_rules_switched_on ~prop =
  if prop then !opt_predicate_pattern_rules else !opt_data_pattern_rules

(* The generic inverse of [indname], where it is switched on
   ([inversion_switched_on]), followed, where their switch is set, by its
   pattern rules.  The inverse comes first, so that it is assembled from
   the template as built rather than from the refreshed cache. *)
let add_inverse_and_pattern_rules indname ~prop =
  if not (inversion_switched_on indname ~prop) then return ()
  else
    add_inversion_axioms indname >>= fun () ->
    if pattern_rules_switched_on ~prop then add_pattern_rules indname
    else return ()

let clear_declarations () =
  Hashtbl.clear declaration_templates;
  Hashtbl.clear declaration_covers
