(* The inversion axioms of an inductive family: the template of its inverse
   and the generic inverse. *)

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

(* How the arguments [retained] of the translation of an application line
   up with its arguments, given which are informative ([mask]).  The
   translation drops the arguments of the parameters that are proofs at every
   instance, and keeps a proof given at a parameter of a variable type
   ([Coq_typing.proof_parameters]), so the arguments are attributed only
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

(* The pattern that [read_pat] reads of [t] and its translation, read of [t]
   alone, with its parameters and stuck terms as [t] has them. *)
let rec source_pat ctx ~varying ~vars t =
  match flatten_app t with
  | Var x, [] when List.mem x vars -> Spec_rules.PVar x
  | Const d, args ->
     begin match Coq_erasure.constructor_argument_mask ~varying ctx d args with
     | Some (params_num, mask) ->
        let informative part =
          List.filter_map
            (fun (arg, kept) -> if kept then Some arg else None)
            (part (List.combine args mask))
        in
        Spec_rules.PCtor
          (d, informative (Hhlib.take params_num),
           List.map (source_pat ctx ~varying ~vars)
             (informative (Hhlib.drop params_num)))
     | None -> Spec_rules.PStuck t
     end
  | _ -> Spec_rules.PStuck t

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
  ts_empty : bool;
  ts_states_nothing : bool;
  (* whether the inverse states nothing of the constructors: that of a
     [Prop]-sorted family with no parameter and no index, which is built from
     the outer part alone ([add_inversion_axiom]) *)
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
         let classified =
           List.map2 (fun (name, ty) informative -> (name, ty, not informative))
             vars (Coq_erasure.informative_index_mask [] vars)
         in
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
       Some { ts_empty = constrs = [];
              ts_states_nothing = not data && args = []; ts_build = build }

(* The template of the inverse of [indname] at the closed parameters
   [params], with no [tm_params] ([template_stages]).  A family with no
   constructor has one with no branch, and [eq] has one, though neither
   has an inverse. *)
let inverse_template indname params =
  match
    template_stages indname
      (fun params_num args ->
         ([], params, Coq_erasure.index_formals_of args params params_num))
  with
  | Some stages ->
     stages.ts_build ~branches:true >>= fun template ->
     return (Some template)
  | None -> return None

(* The instance of a declaration's template: the declaration's own
   parameters. *)
let declaration_instance params_num args =
  let param_formals = Hhlib.take params_num args in
  (param_formals, mk_vars param_formals, Hhlib.drop params_num args)

(* Whether the generic inverse of [indname], [Prop]-sorted with [prop], is
   switched on: inversion axioms are on for its sort and it is not [eq].
   [template_stages] and [optional_scope] check that every constructor is
   declared and that a data family is not a subset at the declaration. *)
let inversion_switched_on indname ~prop =
  if prop then
    opt_prop_inversion_axioms &&
      indname <> Hhutils.lib_ref_name "core.eq.type"
  else
    opt_inversion_axioms

(* Whether the local facts may be derived from the inverse of [indname] at [params] in [ctx]: for a data family regular at [params]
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
let root_match tm br =
  let open Spec_rules in
  let targets = List.map (fun x -> PVar x) (informative_names tm.tm_formals) in
  if not (opt_precise_inversion || br.br_spine = None) then
    ([], [])
  else if !opt_inversion_simplification then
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
       let (solved, residual) = root_match tm br in
       Spec_rules.alternative ~subject:tm.Spec_rules.tm_subject br solved
         residual)
    tm.Spec_rules.tm_branches

(* The rule of the generic inverse of the template [tm] with the
   alternatives [alternatives]: their disjunction under the antecedent of
   the inverse ([inverse_antecedent]). *)
let inverse_rule tm alternatives =
  inverse_antecedent tm
    (Spec_rules.inverse_body ~atom:tm.Spec_rules.tm_atom alternatives)

(* The formula of the generic inverse from its template [tm]: one empty
   alternative where [ts_states_nothing], and otherwise those of the
   branches. *)
let inverse_formula stages tm =
  inverse_rule tm
    (if stages.ts_states_nothing then
       [{ Spec_rules.alt_links = []; alt_equations = []; alt_recursive = [] }]
     else
       inverse_alternatives tm)

(******************************************************************************)
(* The index positions of a family *)

(* What an informative index position is, by its type at the declaration's
   formal parameters ([index_position]). *)
type index_position = Data_position | Type_index | Not_stable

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

(******************************************************************************)
(* The axioms of a family *)

(* The generic inverse [$_inversion_<indname>] of [indname], [Prop]-sorted
   with [prop], where it is switched on ([inversion_switched_on]); the only
   inverse of the family whatever the setting of Hammer
   InversionSimplification.  There is none unless every constructor is
   declared: search filters can omit a constructor independently of its
   inductive, and exhaustiveness over a partial list of constructors would
   be unsound.  A family with no constructor has no inverse, and a
   [Prop]-sorted family with no parameter and no index has [$True] under its
   antecedent, built without reading the constructors. *)
let add_inversion_axiom indname ~prop =
  debug 2 (fun () -> print_endline ("add_inversion_axiom: " ^ indname));
  if not (inversion_switched_on indname ~prop) then return ()
  else
    match template_stages indname declaration_instance with
    | None | Some { ts_empty = true; _ } -> return ()
    | Some stages ->
       stages.ts_build ~branches:(not stages.ts_states_nothing) >>= fun tm ->
       add_axiom
         (mk_axiom (Atp_names.inversion_name indname)
            (inverse_formula stages tm))
