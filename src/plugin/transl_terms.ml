(* The translation of terms, propositions, type guards and definitions, with
   the lifting of functions, fixpoints, case expressions and types.  The
   functions that translate are mutually recursive, so they are all here. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Transl_state
open Transl_case

(******************************************************************************)
(* Classification of terms and types *)

(* Whether the variable [name] of [ctx] is a proof, a variable whose type
   cannot be computed being none. *)
let is_proof_var ctx name =
  try Coq_typing.check_proof_var ctx name
  with e when CErrors.noncritical e -> false

(* Whether [convert_term] converts [tm] in [ctx] to the erased proof: a proof
   variable, or a full application, possibly to more arguments, of
   [eq_refl], [eq_trans], [eq_sym] or [JMeq_refl]. *)
let proof_like_after_erasure ctx tm =
  match tm with
  | Var name -> is_proof_var ctx name
  | _ ->
     match flatten_app tm with
     | Const name, args ->
        if Coq_stdnames.is_init_logic "eq_refl" name then
          List.length args >= 2
        else if Coq_stdnames.is_init_logic "eq_trans" name then
          List.length args >= 6
        else if Coq_stdnames.is_init_logic "eq_sym" name then
          List.length args >= 4
        else if Coq_stdnames.is_jmeq "JMeq_refl" name then
          List.length args >= 2
        else
          false
     | _ -> false

(* Whether [convert_term] lifts [tm] in [ctx], when it is not
   [proof_like_after_erasure], to a [$_prop_] symbol of its own at each
   conversion: a connective, a negation, or a proposition that is not an
   application. *)
let lifts_proposition ctx tm =
  match tm with
  | Var _ | Const _ -> false
  | App (App (Const c, _), _) when is_bin_logop c -> true
  | App (Const "~", _) -> true
  | App _ -> false
  | _ -> Coq_typing.check_prop ctx tm

(* The declaration of the inductive that [ty] is an application of
   ([Coq_erasure.get_inductive]) and the arguments of [ty]; [None] where [ty]
   is no application of an inductive of the declarations. *)
let inductive_application ty =
  match flatten_app ty with
  | (Const c, args) ->
     Option.map (fun decl -> (decl, args)) (Coq_erasure.get_inductive c)
  | _ -> None

(* A type whose occurrence as a term asks for its membership definition.  A
   proposition does not: its inhabitants
   are erased proofs.  Nor does the statement of a proof whose head is such
   a type (as [wrap True], a proposition by template polymorphism), which
   [prop_to_formula] converts without the hook of [convert]; nor a type
   definition, whose unfolding axiom already relates its membership to the
   guard at its body.  The head is read as written, before any reduction,
   so that only inductive types are classified for it.  A partial
   application, such as each prefix that [convert] visits, is no type. *)
let is_membership_candidate ty =
  match inductive_application ty with
  | Some ((_, _, ind_ty, _), args) ->
     List.length args = Coq_erasure.telescope_length ind_ty &&
       Coq_typing.check_type_target_is_type ind_ty
  | None -> false

(* Whether a variable of the context slice of [ty] in [ctx] has a type whose
   target is a sort. *)
let slice_binds_type ctx ty =
  List.exists
    (fun (_, var_ty) -> Coq_typing.check_type_target_is_sort var_ty)
    (Coq_erasure.context_slice ctx [ty])

(* [None] when the scrutinee of the case [tm] is an erased proof, and
   otherwise the proof variables of [ctx] that [tm] mentions, in the order of
   [ctx].  The lift of the case is shared through its canonical form only
   when this is [Some []]. *)
let case_proof_dependencies ctx tm =
  match tm with
  | Case (_, (Cast (Const "$Proof", _) | Const "$Proof"), _, _, _, _) -> None
  | _ ->
      Some
        (List.fold_right
           (fun (name, _) acc ->
              if var_occurs name tm && is_proof_var ctx name then name :: acc
              else acc)
           ctx [])

(* Whether the proposition [body] renders as [p(t)] for a Const-headed
   application [t], so that its definitional equivalence has a term on each
   side and may also be stated as an equation of terms.  A connective,
   [$True], [$False] or any other head renders as a compound formula. *)
let is_atomic_prop_body body =
  match flatten_app body with
  | (Const(c), _) -> not (is_logop c) && c <> "$True" && c <> "$False"
  | _ -> false

let has_term_equation body = opt_prop_def_term_eqs && is_atomic_prop_body body

(* Whether the product [ty] in [ctx] is not dependent and its domain is no
   proposition, so that [remove_type] translates it as [$_arrow] applied to
   its domain and codomain. *)
let is_arrow ctx ty =
  match ty with
  | Prod (vname, ty1, ty2) ->
      not (var_occurs vname ty2) && not (Coq_typing.check_prop ctx ty1)
  | _ -> false

(* Whether the return type of a case in [ctx] has a proposition as its
   target, so that [case_lifting] states the case by its two propositional
   bounds. *)
let rec returns_proposition ctx = function
  | Lam (name, ty, body) -> returns_proposition ((name, ty) :: ctx) body
  | SortProp -> true
  | Quant _ | Equal _ -> true
  | target ->
      let raw_logic_head =
        match flatten_app target with
        | Const name, _ ->
            List.exists
              (fun basename -> Coq_stdnames.is_init_logic basename name)
              [ "True"; "False"; "and"; "or"; "iff"; "eq"; "ex" ]
        | _ -> false
      in
      raw_logic_head || Coq_typing.check_prop ctx target

(* The definition of [name] by [value] at the closed type [ty], at
   [SortProp] when [ty] is a proposition and [SortType] otherwise. *)
let closed_definition name value ty =
  mk_def name value ty
    (if Coq_typing.check_prop [] ty then SortProp else SortType)

(* The definition of the symbol [name] of a let ([remove_let]) or a cast
   ([remove_cast]) standing for [value] at [ty] in [ctx], closed over the
   free variables of [value] and [ty], and the term that stands for [value]:
   [name] applied to those variables. *)
let lift_definition ctx name value ty =
  let fvars = get_fvars ctx (App (value, ty)) in
  (closed_definition name (mk_long_lam fvars value) (mk_long_prod fvars ty),
   mk_long_app (Const name) (mk_vars fvars))

let case_occurrence_key ctx tm =
  match case_proof_dependencies ctx tm with
  | None -> fresh_proof_case_key ()
  | Some [] -> ""
  | Some proof_dependencies ->
     !translation_owner ^ "\000" ^ String.concat "\000" proof_dependencies

(* A lifted symbol is defined at the number of context arguments which survive
   translation. *)
let retained_context_arity ctx =
  List.length
    (List.filter
       (fun (name, _) ->
          not (is_proof_var ctx name))
       (ctx_to_vars ctx))

(***************************************************************************************)
(* Lift-sharing diagnostic *)

(* Lifting mints one symbol per occurrence shape, so one Coq object reached at
   two shapes gets two unrelated names and nothing in the problem relates them.
   Whether sharing those lifts across instantiation is worth its risk is a
   question about corpora, and these counters answer it: they report how many
   symbols each lift kind mints and how many of them an instance match would
   relate, without emitting anything.  Behind COQHAMMER_LIFT_STATS, so a
   default build neither counts nor pays for the matching. *)

let () =
  Lift_stats.add_source
    begin fun () ->
      List.concat_map
        begin fun (kind, c) ->
          let open Hashing in
          List.map (fun (field, n) -> ("hash." ^ kind ^ "." ^ field, n))
            [ ("registered", c.lc_registered); ("queried", c.lc_queried);
              ("linked_fwd", c.lc_linked_fwd); ("linked_rev", c.lc_linked_rev);
              ("attempts", c.lc_attempts); ("filtered", c.lc_filtered);
              ("truncated", c.lc_truncated);
              ("noconst_dropped", c.lc_noconst_dropped) ]
        end
        (Hashing.all_counters ())
    end

let count_lift kind field =
  if Lift_stats.enabled () then Lift_stats.count (kind ^ "." ^ field)

(* [<kind>.minted] counts every symbol the kind mints and the outcome fields
   partition it.  [remove_lambda] adds a fifth outcome, [unnamed], for a lift
   which does not name itself and so neither registers nor links: folding those
   into [unlinked] would report a missing partner where there is no name to
   link one to. *)
let link_outcome link =
  match link with
  | Some l when l.Hashing.ll_new_is_schema -> "linked_rev"
  | Some _ -> "linked_fwd"
  | None -> "unlinked"

(* Looks for a lift this one is related to by instantiation, registers this
   lift, and returns the link so the caller can emit its equation.  Called
   exactly once per minted symbol: registering twice would make a lift a
   candidate partner of itself under a second name. *)
let link_lift kind name cctx ctm =
  let link = Hashing.find_lift_link kind cctx ctm in
  count_lift kind "minted";
  count_lift kind (link_outcome link);
  Hashing.register_lift kind name cctx ctm;
  link

(* Type and lambda lifts link unconditionally: the equation they emit needs the
   registry whether or not the diagnostic is on.  The kinds which do not emit
   link equations yet register only for the diagnostic, so a default build pays
   nothing for them. *)
let record_lift_stats kind name cctx ctm =
  if Lift_stats.enabled () then ignore (link_lift kind name cctx ctm)

(* Stage 2 of the plan would translate a dependent product as
   [$_prod(A, F)], and its codomain object [F] is canonical only when
   [fun x : A => B] eta-contracts to a term not mentioning [x].  Separating the
   two shapes is what decides whether that stage is worth writing. *)
let codomain_eta_contracts vname ty =
  match ty with
  | App(cod, Var(x)) when x = vname -> not (var_occurs vname cod)
  | _ -> false

let record_type_lift_shape eligible cctx cty =
  if Lift_stats.enabled () then
    let shape =
      if eligible then
        (* translated structurally as [$_arrow], so no name is minted *)
        "arrow"
      else
        match cty with
        | Prod(vname, ty1, ty2) ->
           if (try Coq_typing.check_prop cctx ty1 with _ -> false) then
             "prop_domain"
           else if not (var_occurs vname ty2) then
             (* a non-dependent non-Prop-domain product which the eligibility
                test nevertheless rejected: a canary, expected to stay at 0 *)
             "nondep_other"
           else if codomain_eta_contracts vname ty2 then
             "dep_eta"
           else
             "dep_noneta"
        | _ ->
           "other"
    in
    Lift_stats.count ("type.shape." ^ shape)

(* A structural former identifies a type by its *translated* parts, so two Coq
   types differing only in erased content share one object -- [T eq_refl -> nat]
   and [T q -> nat] with [q] an erased proof variable are both
   [$_arrow(cT, cnat)] -- while [guard_leaf] may classify only one of them as a
   refinement.  One object then carries two different unfolding axioms.  That is
   not unsound: every identification [convert] makes is an equality valid under
   proof irrelevance, so the several guards are simultaneously true of the same
   object.  What it does mean is that sharing propagates any per-type guard bug
   to every occurrence, so census how often the guards actually differ.  Nothing
   emitted changes. *)
let type_unfolding_hash : (coqterm, coqterm) Hashtbl.t = Hashtbl.create 128

(* Which of a term's leading lambda binders erase, outermost first.
   [match_instance] is syntactic on unerased [coqterm]s, so a schema whose
   binder type is a canonical variable matches an instance whose binder is a
   proof.  The schema's binder survives translation and the instance's does
   not, so the two lifts' symbols are applied at different arities: the
   instance's link application then has exactly the shape of its own saturated
   definition equation, and the two together equate a value with a function.
   Comparing the profiles is what keeps a link between such a pair from being
   emitted. *)
let binder_erasure_profile ctx tm =
  let rec collect ctx tm acc =
    match tm with
    | Lam(vname, ty, body) ->
       let erased = try Coq_typing.check_prop ctx ty with _ -> false in
       collect ((vname, ty) :: ctx) body (erased :: acc)
    | _ -> List.rev acc
  in
  collect ctx tm []

(* Every binder of an unfolding axiom is minted fresh -- the subject variable
   and, through [make_guard], each variable the guard quantifies -- so two
   structurally identical unfoldings differ as built.  Compare them
   alpha-normalized.  The context to canonicalize against is the free variables
   the formula actually mentions, not the lift's whole context: canonical
   numbering continues past the context, a lift's context may bind variables
   its type never mentions, and their count would otherwise shift the number of
   every bound variable.  Subjects need no normalization -- they are built from
   the canonical variables already, so one object is one term.

   Normalizing and comparing whole formulas is not free, so it is done only
   when someone is looking: with the diagnostic on, or in a debug build. *)
let record_unfolding_sharing axname fvars subject fla =
  if Lift_stats.enabled () || opt_debug_level >= 1 then
    let names = get_free_varnames fla in
    let ctx = vars_to_ctx (List.filter (fun (x, _) -> List.mem x names) fvars) in
    let (_, fla, _) = Hashing.canonical ctx fla in
    match Hashtbl.find_opt type_unfolding_hash subject with
    | None -> Hashtbl.add type_unfolding_hash subject fla
    | Some fla0 ->
       if fla0 = fla then
         Lift_stats.count "type.guard_shared"
       else
         begin
           Lift_stats.count "type.guard_heterogeneous";
           log 1 ("heterogeneous unfolding for the shared type object " ^
                  string_of_coqterm subject ^ " in " ^ axname)
         end

(******************************************************************************)
(* Constants with a translation of their own *)

let is_transport_constant name =
  List.exists (fun basename -> Coq_stdnames.is_init_logic basename name)
    [ "eq_rect"; "eq_rec"; "eq_ind"; "eq_rect_r"; "eq_rec_r"; "eq_ind_r" ]

let is_false_rect_constant name = Coq_stdnames.is_init_logic "False_rect" name

let is_wf_fix_constant name = Coq_stdnames.is_init_wf "Fix" name

let is_wf_fix_f_constant name = Coq_stdnames.is_init_wf "Fix_F" name

let is_program_fix_sub_constant name = Coq_stdnames.is_program_wf "Fix_sub" name

let is_program_fix_f_sub_constant name = Coq_stdnames.is_program_wf "Fix_F_sub" name

let specif_constant basename =
  let core = "Corelib.Init.Specif." ^ basename
  and coq = "Coq.Init.Specif." ^ basename
  and stdlib = "Stdlib.Init.Specif." ^ basename in
  if Defhash.mem core then core else if Defhash.mem coq then coq else stdlib

let erase_false_rect_type_arg ctx tm =
  if opt_dependent_types then
    match flatten_app tm with
    | Const name, ty :: args
         when is_false_rect_constant name && args <> [] && ty <> type_any &&
              Coq_erasure.has_erasable_content ctx ty ->
       (* Impossible branches may mention a collapsed refinement package in
          the eliminated result type, but the proof argument is erased and the
          branch is unreachable.  Keep the ordinary opaque eliminator and replace
          only the type parameter by [$Any] so no sig/exist bridge leaks into a
          definition axiom. *)
       Some (mk_long_app (Const name) (type_any :: args))
    | _ -> None
  else
    None

let transport_full_arity = 6

let erase_transport_head tm =
  if opt_dependent_types then
    match flatten_app tm with
    | Const name, args
         when name <> !translation_owner && is_transport_constant name &&
              List.length args >= transport_full_arity ->
       (* Inline an occurrence of the generic transport definition equation.
          The defining equation's own left-hand side stays intact.  Preserve
          applications after the transport spine, e.g. [(eq_rect ... f ... e) x]
          becomes [f x]. *)
       Some (mk_long_app (List.nth args 3) (Hhlib.drop transport_full_arity args))
    | _ -> None
  else
    None

(******************************************************************************)
(* Guards and membership definitions *)

(* The inductive, parameters, indices, class tag and suspended class of the
   type [ty] at which a guard has an expansion ([expand_guard_leaf]), or
   [None] where the guard is the typing atom, as for a regular, unavailable
   or malformed inductive.  The class itself is wanted only where the guard
   is expanded, not where it is a membership atom. *)
let expanded_occurrence ctx ty =
  if opt_dependent_types then
    try
      match Coq_erasure.saturated_occurrence ty with
      | Some (indname, params, indices) ->
          begin match Coq_erasure.classify_tagged ctx indname params with
          | (Coq_erasure.TSubset | Coq_erasure.TEnum | Coq_erasure.TEmpty
             as tag), cls ->
              Some (indname, params, indices, tag, cls)
          | (Coq_erasure.TPropSingleton | Coq_erasure.TRegular), _ -> None
          end
      | None -> None
    with e when CErrors.noncritical e -> None
  else
    None

(* The instance at which [guard_leaf] states a guard at an occurrence of the
   inductive [indname] at [params] in [ctx]: the family at [params] applied
   to fresh index variables, canonical in the context slice it depends on, so
   that one instance stands for every occurrence at those parameters,
   whatever its indices and however its type is written -- through the
   variable of a let it is a symbol minted at each conversion of the let.
   The membership definition of an instance quantifies over its index
   variables, so it speaks for every occurrence. *)
let guard_instance ctx indname params =
  let formals =
    match Coq_erasure.get_inductive indname with
    | Some (_, params_num, ind_ty, _) ->
       Coq_erasure.index_formals_of (Coq_typing.get_type_args ind_ty) params
         params_num
    | None -> internal_error "guard instance of an unavailable inductive"
  in
  let ty = mk_long_app (Const indname) (params @ mk_vars formals) in
  let key =
    Hashing.canonical_key
      (Coq_erasure.context_slice (List.rev_append formals ctx) [ty]) ty
  in
  (Hashing.key_context key, Hashing.key_term key)

(* [make ()], a translation kept where it is [Some _].  What a translation
   that gives [None] did is retracted ([trial]), membership definitions
   among the cache entries. *)
let tentatively make =
  let (result, settle) = trial make in
  settle (Option.has_some result);
  result

(* The instances whose membership definitions are being built, innermost
   first, each with the symbol of its definition, or with none where its
   guard is expanded one level for want of a shared atom. *)
let defining_guards = ref []

(* [make ()] with [instance] and its [symbol] on [defining_guards]. *)
let defining_guard instance symbol make =
  Hhlib.with_ref defining_guards ((instance, symbol) :: !defining_guards) make

(* Whether the guard at [instance] may be defined, or expanded one level,
   while the instances on [defining_guards] are: where [instance] is smaller
   than every instance of its family among them, or no instance of its family
   is among them.  A family nested in itself through its parameters is met
   at a smaller instance, a subterm of its parameters; an instance that is
   not smaller is where a chain could go on for ever, as at a constructor
   whose payload mentions the family at a grown parameter, [G (S n)] in a
   payload of [G n].  Along a chain of instances each of which is smaller
   than the ones before it, the sizes of the instances of each family
   strictly decrease, and the families are finitely many, so the chain of
   nested definitions ends, at a depth that depends on the instances
   only. *)
let shrinks_chain (_, ty) =
  let family ty = fst (flatten_app ty) in
  List.for_all
    (fun ((_, other), _) ->
       family other <> family ty || term_size ty < term_size other)
    !defining_guards

(* By symbol, the axioms of the membership definitions, each with those of
   the lifts and definitions built while it was.  Bound tentatively, as the
   definitions are. *)
let definition_bundles = Hashtbl.create 17

(***************************************************************************************)
(* Lambda-lifting, fix-lifting and case-lifting *)

(* The following mutually recursively defined functions return
   (coqterm axioms_monad) or (unit axioms_monad). *)

let rec emit_definition_equation ?premise axname name fvars lvars body =
  let vars = fvars @ lvars in
  let lhs = mk_long_app (Const(name)) (mk_vars vars) in
  let body_is_prop = Coq_typing.check_prop (List.rev vars) body in
  let mk_eqv ctx =
    let mk_eqv =
      if Coq_typing.check_prop ctx body then
        mk_equiv
      else
        mk_eq
    in
    let eqv = mk_eqv lhs body in
    match premise with
    | Some prem -> mk_impl prem eqv
    | None -> eqv
  in
  (* the equivalence and the term equation are closed the same way; each call
     builds its own computation, since binding one twice would run it twice *)
  let close_formula mk_body =
    if !wf_mark then
      (* WF-recursion model note: these equations are not read as
         delta-unfolding in the term model.  They are Coq theorems only with
         the erased PI premises (Fix_eq), and semantically describe a total
         extension outside those premises; the consistency canaries check this
         load-bearing path. *)
      make_fol_forall_keep_prop_premises [] vars (mk_body (List.rev vars))
    else
      close fvars
        begin fun ctx ->
          let tm = mk_body (List.rev_append lvars ctx) in
          if !opt_closure_guards || opt_lambda_guards then
            prop_to_formula ctx (mk_long_forall lvars tm)
          else
            make_fol_forall ctx lvars tm
        end
  in
  (* A transparent Prop-valued definition with an atomic body also occurs in
     term position, where the equivalence identifies nothing; see
     `opt_prop_def_term_eqs'.  A premised or WF-marked equation is not a
     conversion, so it gets no term-level counterpart. *)
  let term_eq =
    premise = None && not !wf_mark && body_is_prop &&
    has_term_equation body
  in
  close_formula mk_eqv
  >>=
  (fun tm -> add_axiom (mk_axiom axname tm))
  >>
  begin
    if term_eq then
      close_formula (fun _ -> mk_eq lhs body) >>=
      (fun tm -> add_axiom (mk_axiom (Atp_names.suffixed axname "term") tm))
    else
      return ()
  end
  >>
  convert (List.rev fvars) (mk_long_app (Const(name)) (mk_vars fvars))

and lambda_lifting ?siblings wf_fix_names axname name fvars lvars1 tm =
  debug 3 (fun () -> print_header "lambda_lifting" tm (fvars @ lvars1));
  let rec extract_lambdas tm acc =
    match tm with
    | Lam(vname, vtype, body) -> extract_lambdas body ((vname, vtype) :: acc)
    | _ -> (List.rev acc, tm)
  in
  let (lvars2, body2) = extract_lambdas tm []
  in
  let lvars = lvars1 @ lvars2
  in
  match erase_transport_head body2 with
  | Some body3 ->
     emit_definition_equation axname name fvars lvars body3
  | None ->
  let wf_recursion_equation tm =
    if name = "" then
      None
    else
      let rec_call_args xname yname lvars_ext =
        List.map
          (fun (vname, _) -> if vname = xname then Var(yname) else Var(vname))
          (fvars @ lvars_ext)
      in
      let build a_ty rel f x lvars_ext =
        match x with
        | Var xname when List.mem_assoc xname lvars_ext ->
           let yname = refresh_varname "wfarg" in
           let hname = refresh_varname "wfproof" in
           let rel_y_x = mk_long_app rel [ Var(yname); x ] in
           let rec_fun =
             Lam(yname, a_ty,
                 Lam(hname, rel_y_x,
                     mk_long_app (Const(name)) (rec_call_args xname yname lvars_ext)))
           in
           let unfolded = simpl (mk_long_app f [ x; rec_fun ]) in
           Some(lvars_ext, unfolded)
        | _ -> None
      in
      let build_program_sub helper_name a_ty rel f x =
        let yname = refresh_varname "wfarg" in
        let zname = refresh_varname "wfarg" in
        let subset_pred = Lam(zname, a_ty, mk_long_app rel [ Var(zname); x ]) in
        let proj1_sig = specif_constant "proj1_sig" in
        let rec_arg = mk_long_app (Const(proj1_sig)) [ a_ty; subset_pred; Var(yname) ] in
        let rec_fun = Lam(yname, type_any, mk_long_app (Const(helper_name)) [ rec_arg ]) in
        Some(lvars, program_wf_simpl (mk_long_app f [ x; rec_fun ]))
      in
      let program_fix_sub_components tm =
        match flatten_app tm with
        | Const cname, args when is_program_fix_sub_constant cname && List.length args >= 5 ->
           Some(List.nth args 0, List.nth args 1, List.nth args 4)
        | Const cname, args when is_program_fix_f_sub_constant cname && List.length args >= 4 ->
           Some(List.nth args 0, List.nth args 1, List.nth args 3)
        | _ -> None
      in
      try
        match flatten_app tm with
        | Const helper_name, [x] ->
           begin
             try
               match program_fix_sub_components (coqdef_value (Defhash.find helper_name)) with
               | Some(a_ty, rel, f) -> build_program_sub helper_name a_ty rel f x
               | None -> None
             with _ -> None
           end
        | Const cname, args when is_program_fix_sub_constant cname && List.length args >= 6 ->
           let a_ty = List.nth args 0
           and rel = List.nth args 1
           and f = List.nth args 4
           and x = List.nth args 5
           in
           build_program_sub name a_ty rel f x
        | Const cname, args when is_program_fix_f_sub_constant cname && List.length args >= 5 ->
           let a_ty = List.nth args 0
           and rel = List.nth args 1
           and f = List.nth args 3
           and x = List.nth args 4
           in
           build_program_sub name a_ty rel f x
        | _ ->
        match flatten_app tm with
        | Const cname, args when is_wf_fix_constant cname && List.length args >= 5 ->
           let a_ty = List.nth args 0
           and rel = List.nth args 1
           and f = List.nth args 4
           and rest = Hhlib.drop 5 args
           in
           begin match rest with
           | [] ->
              let xname = refresh_varname "wfarg" in
              build a_ty rel f (Var xname) (lvars @ [ (xname, a_ty) ])
           | [Var xname as x] when List.mem_assoc xname lvars ->
              build a_ty rel f x lvars
           | _ -> None
           end
        | Const cname, args when is_wf_fix_f_constant cname && List.length args >= 6 ->
           let a_ty = List.nth args 0
           and rel = List.nth args 1
           and f = List.nth args 3
           and x = List.nth args 4
           in
           build a_ty rel f x lvars
        | _ -> None
      with _ -> None
  in
  match wf_recursion_equation body2 with
  | Some(lvars, body3) ->
     wf_mark := true;
     begin match simpl body3 with
     | Fix(_) -> fix_lifting wf_fix_names axname name fvars lvars body3
     | Case(_) -> case_lifting wf_fix_names axname name fvars lvars body3
     | _ -> emit_definition_equation axname name fvars lvars body3
     end
  | None ->
  match body2 with
  | Fix(_) ->
     fix_lifting ?siblings wf_fix_names axname name fvars lvars body2
  | Case(_) ->
     case_lifting wf_fix_names axname name fvars lvars body2
  | _ ->
     emit_definition_equation axname name fvars lvars body2

and fix_lifting ?(siblings = []) wf_fix_names axname dname fvars lvars tm =
  debug 3 (fun () -> print_header "fix_lifting" tm (fvars @ lvars));
  match tm with
  | Fix(cft, k, recargs, names, types, bodies) ->
      let fix_id = unique_id ()
      in
      let names1 = List.map (Atp_names.fix_name fix_id) names
      in
      (* A component that has a sibling constant ([siblings], given only
         for the block that is the value of a definition) is named by it and
         not lifted: the sibling's own bundle states its equations. *)
      let sibling j = Option.flatten (List.nth_opt siblings j)
      in
      let names2 =
        List.mapi (fun j name2 -> Option.default name2 (sibling j))
          (if axname = "" then names1
           else Hhlib.take k names1 @ [ dname ] @ Hhlib.drop (k + 1) names1)
      and axnames =
        if axname = "" then names1 else Hhlib.take k names1 @ [ axname ] @ Hhlib.drop (k + 1) names1
      in
      let vars = mk_vars (fvars @ lvars)
      in
      let env = List.map2 (fun name name2 -> (name, mk_long_app (Const(name2)) vars)) names names2
      in
      let prep = simple_substs env in
      List.iteri
        (fun j (name2, ty) ->
          let ty2 = mk_long_prod fvars (mk_long_prod lvars ty)
          in
          if sibling j = None then
            try
              Defhash.add
                (closed_definition name2 (Const(name2)) ty2)
            with _ -> ())
        (List.combine names2 types);
      let recarg_is_prop recarg ty =
        try
          let args = Coq_typing.get_type_args ty in
          let (_, recarg_ty) = List.nth args recarg in
          Coq_typing.check_prop (List.rev (fvars @ lvars @ Hhlib.take recarg args)) recarg_ty
        with _ ->
          false
      in
      let recargs_available = List.length recargs = List.length names2 in
      let wf_fix_names2 =
        if cft <> CoqFix then
          (* Cofix unfolding is a status-quo axiom path: no new WF premise
             discipline applies to cofixpoints in this refactor. *)
          []
        else if not recargs_available then
          names2
        else
          List.fold_right
            (fun (name2, (ty, recarg)) acc ->
               if recarg_is_prop recarg ty then name2 :: acc else acc)
            (List.combine names2 (List.combine types recargs)) []
      in
      if wf_fix_names2 <> [] then
        wf_mark := true;
      let wf_fix_names = wf_fix_names2 @ wf_fix_names in
      listM_nth
        (List.mapi
           (fun j ((axname2, name2), body) ->
             if sibling j = None then
               lambda_lifting wf_fix_names axname2 name2 fvars lvars (prep body)
             else
               return (Const(name2)))
           (List.combine (List.combine axnames names2) bodies))
        k
  | _ ->
      failwith "fix_lifting"

and emit_case_equation ?premise axname vars lhs rhs is_prop =
  let mk_eqv = if is_prop then mk_equiv lhs rhs else mk_eq lhs rhs in
  let mk_eqv =
    match premise with
    | Some prem -> mk_impl prem mk_eqv
    | None -> mk_eqv
  in
  (* Split equations carry only computation.  Constructor-pattern equations
     need no guards, and inversion axioms still provide exhaustiveness after
     the old packaged case split is dropped.  When ClosureGuards is enabled
     we use the ordinary guarded closure machinery uniformly. *)
  begin
    if !wf_mark then
      (* WF-recursion model note: premised equations are read through the
         total-extension model outside the erased PI premises, not as
         unconditional delta-unfolding; Fix_eq justifies only the premised
         form and the canaries guard consistency. *)
      make_fol_forall_keep_prop_premises [] vars mk_eqv
    else if !opt_closure_guards then
      close vars (fun ctx -> prop_to_formula ctx mk_eqv)
    else
      make_fol_forall [] vars mk_eqv
  end >>= fun r ->
  add_axiom (mk_axiom axname r)

and emit_case_leaf ?premise axname vars lhs body =
  let ctx = List.rev vars in
  emit_case_equation ?premise axname vars lhs body (Coq_typing.check_prop ctx body)

(* A propositional match denotes a formula, not a program value.  Its
   lifted predicate is bounded from below by all branches and from above
   by one constructor branch; the inhabitation guard keeps both bounds
   vacuous on junk values and empty propositions. *)
and emit_prop_case axname vars lhs indname indty params params_num
    constrs matched_term branches =
  let ctx = List.rev vars in
  let scrutinee, scrutinee_ty =
    match matched_term with
    | Var name ->
       begin try (name, List.assoc name vars) with Not_found ->
         internal_error "case scrutinee is not in scope"
       end
    | _ -> internal_error "propositional case was not normalized"
  in
  let index_formals = case_index_formals indty params params_num in
  let indexing =
    Coq_erasure.occurrence_indexing ctx indname scrutinee_ty
      (lazy index_formals)
  in
  let () =
    match indexing with
    | None -> log 2 ("case-index-omitted: " ^ axname)
    | Some _ -> ()
  in
  let actual_indices =
    match indexing with None -> None | Some (indices, _) -> Some indices
  and informative =
    match indexing with None -> [] | Some (_, informative) -> informative
  in
  let close_fol body =
    let rec close ctx = function
      | (name, ty) :: rest ->
         if Coq_typing.check_prop ctx ty then
           prop_to_formula ctx ty >>= fun premise ->
           close ((name, ty) :: ctx) rest >>= fun r ->
           return (mk_impl premise r)
         else
           close ((name, ty) :: ctx) rest >>= fun r ->
           return (mk_forall name type_any r)
      | [] -> return body
    in
    close [] vars
  in
  let quantify lower args body =
    let rec loop ctx = function
      | (name, ty) :: rest ->
         if Coq_typing.check_prop ctx ty then
           prop_to_formula ctx ty >>= fun premise ->
           loop ((name, ty) :: ctx) rest >>= fun r ->
           return (if lower then mk_impl premise r else mk_and premise r)
         else
           make_guard ((name, ty) :: ctx) ty (Var name) >>= fun guard ->
           loop ((name, ty) :: ctx) rest >>= fun r ->
           let connective = if lower then mk_impl guard r else mk_and guard r in
           return ((if lower then mk_forall else mk_exists) name type_any connective)
      | [] -> return body
    in
    loop ctx args
  in
  let one_branch cname =
    let indices = match actual_indices with None -> [] | Some indices -> indices in
    let (args, patterns, pattern, body) =
      prepare_case_branch vars indname params params_num constrs branches
        indices informative cname
    in
    prop_to_formula (List.rev (vars @ args)) body >>= fun branch_formula ->
    prop_to_formula (List.rev (vars @ args)) (mk_eq (Var scrutinee) pattern)
    >>= fun scrutinee_formula ->
    let index =
      match actual_indices with
      | None -> None
      | Some indices ->
         constructor_index_condition index_formals informative indices patterns
    in
    begin match index with
    | None -> return scrutinee_formula
    | Some premise ->
       prop_to_formula (List.rev (vars @ args)) premise >>= fun index_formula ->
       return (mk_and scrutinee_formula index_formula)
    end >>= fun branch_condition ->
    quantify true args (mk_impl branch_condition branch_formula) >>= fun lower ->
    quantify false args (mk_and branch_condition branch_formula) >>= fun upper ->
    return (lower, upper)
  in
  begin
    if Coq_typing.check_prop ctx scrutinee_ty then
      prop_to_formula ctx scrutinee_ty
    else
      make_guard ctx scrutinee_ty (Var scrutinee)
  end >>= fun inhabitation ->
  convert ctx lhs >>= fun predicate ->
  mapM one_branch constrs >>= fun bounds ->
  let lowers = List.map fst bounds and uppers = List.map snd bounds in
  let lower_conjs = match lowers with [] -> Const("$True") | _ -> join_right mk_and lowers in
  let upper_disjs = match uppers with [] -> Const("$False") | _ -> join_right mk_or uppers in
  close_fol (mk_impl (mk_and inhabitation lower_conjs) predicate) >>= fun lower ->
  add_axiom (mk_axiom (Atp_names.suffixed axname "lower") lower) >>
  close_fol (mk_impl (mk_and inhabitation predicate) upper_disjs) >>= fun upper ->
  add_axiom (mk_axiom (Atp_names.suffixed axname "upper") upper)

and case_aux_value vars indname matched_term return_type raw_return_type params_num branches indty =
  let z = refresh_varname "case" in
  let ctx = List.rev vars in
  let fallback_scrutinee_ty =
    get_case_scrutinee_type indty return_type params_num
  in
  let scrutinee_ty =
    if Coq_typing.check_prop ctx fallback_scrutinee_ty then
      match infer_term_type ctx matched_term with
      | Some ty -> ty
      | None -> fallback_scrutinee_ty
    else
      fallback_scrutinee_ty
  in
  (* get_case_scrutinee_type reads the type off the return predicate, so for
     an indexed family it mentions the predicate's own index binders, which
     nothing here binds.  The binder standing for the scrutinee must be typed
     in the scope of [vars] alone, or the lifted case is hash-consed against
     a context too short for it; the scrutinee's inferred type is that same
     type with the indices instantiated.  When inference cannot recover such
     a closed type, the auxiliary link is omitted instead of being lifted
     against a context too short for it. *)
  let is_closed ty = term_fvars_subset (List.map fst vars) ty in
  let scrutinee_ty =
    if is_closed scrutinee_ty then
      Some scrutinee_ty
    else
      match infer_term_type ctx matched_term with
      | Some ty when is_closed ty -> Some ty
      | _ -> None
  in
  match scrutinee_ty with
  | None -> return None
  | Some scrutinee_ty ->
  let scrutinee_is_prop = Coq_typing.check_prop ctx scrutinee_ty in
  let aux_case = Lam(z, scrutinee_ty,
                     Case(indname, Var(z), return_type, raw_return_type,
                          params_num, branches)) in
  let occurrence_key =
    if scrutinee_is_prop then
      fresh_proof_case_key ()
    else
      case_occurrence_key ctx aux_case
  in
  with_lift_dependencies (fun () ->
    find_or_insert_case occurrence_key ctx aux_case
      begin fun cctx ctm ->
        match ctm with
        | Lam(_, _, Case(indname2, _, _, _, _, _)) ->
           let name = Atp_names.case_name indname2 (unique_id ()) in
           record_lift_stats "case_aux" name cctx ctm;
           lambda_lifting [] name name (ctx_to_vars cctx) [] ctm
        | _ -> internal_error "case auxiliary lifting lost its normalized case body"
      end) >>= fun aux ->
  if scrutinee_is_prop then
    return (Some aux)
  else
    convert ctx matched_term >>= fun mt ->
    return (Some (App(aux, mt)))

(* The link equation for a case whose scrutinee is not a variable.
   [case_aux_value] declines when the scrutinee's type cannot be closed over
   [vars]; every other case omission is logged, so log that one too rather
   than let the equation disappear with nothing in the dump to point at. *)
and emit_case_link ?premise axname vars lhs indname matched_term return_type
    raw_return_type params_num branches indty is_prop =
  case_aux_value vars indname matched_term return_type raw_return_type
    params_num branches indty
  >>= function
  | None ->
     log 2 ("case-axiom-omitted: unresolved-scrutinee-type " ^ axname ^
            " (" ^ indname ^ ")");
     return ()
  | Some rhs -> emit_case_equation ?premise (Atp_names.suffixed axname "link") vars lhs rhs is_prop

and case_lifting wf_fix_names axname0 name0 fvars lvars tm =
  debug 3 (fun () -> print_header "case_lifting" tm (fvars @ lvars));
  let dependency_owner =
    if axname0 = "" then !translation_owner
    else Atp_names.drop_def_prefix axname0
  in
  let collapse_prop_singleton vars indname constrs params params_num branches =
    match constrs, branches with
    | [cname], [(n, branch)] ->
       let (_, args) =
         Coq_erasure.constructor_index_data params params_num cname
       in
       if List.length args <> n then
         internal_error "propositional singleton constructor telescope arity mismatch"
       else
         let args = refresh_case_args vars args in
         let body = simpl (mk_long_app branch (mk_vars args)) in
         let body = subst_proof_args (List.rev vars) args body in
         if wf_fix_names <> [] && is_acc_ind indname && term_mentions_const wf_fix_names body then
           begin
             (* WF guardrail: erasing an Acc proof on a recursive path would
                produce the forbidden unconditional WF-unfolding equation.
                Fix_eq justifies only the premised equation, and the total-
                extension model accounts for values outside the premise. *)
             wf_mark := true;
             Some body
           end
         else
           Some body
    | _ -> internal_error "propositional singleton has an unexpected constructor shape"
  in
  (* Termination follows the structure of the generated statement: first the
     number of root case/lambda/fix nodes remaining to compile, then the node
     count.  Non-variable scrutinees are replaced by fresh variables in
     hash-consed auxiliary cases; the remaining branches recurse into proper
     bodies or delegate to value translation. *)
  let rec compile_case ?premise lhs vars axname body =
    match simpl body with
    | Case(indname, matched_term, return_type, raw_return_type, params_num, branches) as case_body ->
       let df =
         try Defhash.find indname with Failure _ ->
           internal_error ("missing inductive declaration: " ^ indname)
       in
       begin
         match df with
         | (_, IndType(_, constrs, pnum), indty, _) ->
            if pnum <> params_num then
              internal_error "case parameter arity disagrees with its inductive declaration";
            let raw_params = get_case_params indty raw_return_type params_num in
            let normalized_scrutinee_ty =
              get_case_scrutinee_type indty return_type params_num
            in
            let (_, normalized_tyargs) = flatten_app normalized_scrutinee_ty in
            let params =
              if List.length normalized_tyargs >= params_num then
                Hhlib.take params_num normalized_tyargs
              else
                raw_params
            in
            let record_case_dependency () =
              (* Every emitted case equation relies on the structural theory
                 of its scrutinee, including proposition-valued matches
                 translated as lower/upper bounds. *)
              Lift_dependencies.record indname;
              Translation_effects.case_dependency dependency_owner indname;
              if !translation_owner <> dependency_owner then
                Translation_effects.case_dependency !translation_owner indname
            in
            if returns_proposition (List.rev vars) return_type
            then
              if not opt_dependent_types ||
                 not (Coq_erasure.complete_inductive constrs)
              then begin
                (* Both propositional bounds quantify over all branches. *)
                log 2 ("case-axiom-omitted: propositional bounds unavailable " ^ axname);
                return ()
              end
              else begin
                record_case_dependency ();
                match matched_term with
                | Var _ ->
                   emit_prop_case axname vars lhs indname indty params params_num
                     constrs matched_term branches
                | _ ->
                   emit_case_link ?premise axname vars lhs indname matched_term
                     return_type raw_return_type params_num branches indty true
              end
            else if Coq_typing.check_type_target_is_prop indty then
              if not opt_dependent_types ||
                 not (Coq_erasure.complete_inductive constrs)
              then begin
                log 2 ("case-axiom-omitted: proof elimination unavailable " ^ axname);
                return ()
              end
              else begin
                match matched_term with
                | Var _ ->
                begin
                  match
                    Coq_erasure.classify (List.rev vars) indname params
                  with
                  | Coq_erasure.CEmpty ->
                     (* An elimination from an empty proposition is unreachable.
                        Its lifted denotation is intentionally unconstrained. *)
                     return ()
                  | Coq_erasure.CPropSingleton ->
                     begin
                       match collapse_prop_singleton vars indname constrs params params_num branches with
                       | None ->
                          (* The WF-recursion ablation deliberately omits this
                             equation; it never substitutes an opaque value. *)
                          return ()
                       | Some body2 ->
                          record_case_dependency ();
                          (* Singleton elimination is proof-irrelevant: the
                             unique branch is the value for every inhabitant,
                             so the equation needs no premise. *)
                          compile_case ?premise lhs vars axname body2
                     end
                  | Coq_erasure.CRegular | Coq_erasure.CSubset _ | Coq_erasure.CEnum _ ->
                     internal_error
                       ("informative elimination from a non-singleton proposition " ^
                        indname ^ " with return predicate " ^
                        string_of_coqterm return_type)
                end
                | _ ->
                   record_case_dependency ();
                   emit_case_link ?premise axname vars lhs indname matched_term
                     return_type raw_return_type params_num branches indty false
              end
            else begin
              record_case_dependency ();
              (* [collapses_solved_args] says that a constructor occurrence of
                 this family erases to its carrier alone, dropping the
                 arguments a result index fords (see
                 [subset_constructor_spine]).  Those arguments reach the
                 branch equation only through the fording [prepare_case_branch]
                 performs from the occurrence indices, so without them the
                 equation is not merely coarse but inconsistent, exactly the
                 hazard the fording comment above describes. *)
              let regular_case ~collapses_solved_args () =
                match matched_term with
                | Var scrutinee when var_occurs scrutinee lhs ->
                   let pruning_data =
                     if not opt_dependent_types then
                       None
                     else
                       let scrutinee_ty =
                         try List.assoc scrutinee vars with Not_found ->
                           internal_error
                             "case scrutinee is absent from the normalized context"
                       in
                       let indexing =
                         Coq_erasure.occurrence_indexing (List.rev vars) indname
                           scrutinee_ty
                           (lazy (case_index_formals indty params params_num))
                       in
                       if indexing = None then
                         log 2 ("case-index-omitted: " ^ axname);
                       indexing
                   in
                   if collapses_solved_args && pruning_data = None then begin
                     (* Either the occurrence type does not expose the family
                        or its index telescope could not be classified;
                        either way nothing can be forded.  [whnf_head] is
                        budgeted and its iota rules are constructor-guarded,
                        so a stuck head stays possible however far the
                        normalizer is widened; omitting the equations only
                        loses completeness, while emitting them with a
                        right-hand-side-only binder is outright unsound. *)
                     log 2 ("case-axiom-omitted: unforded-carrier-collapse " ^
                            axname ^ " (" ^ indname ^ ")");
                     return ()
                   end else
                   let branch_indices =
                     match pruning_data with
                     | None -> ([], [])
                     | Some data -> data
                   in
                   let branch_clashes patterns =
                     match pruning_data with
                     | None -> false
                     | Some (indices, informative) ->
                        if List.length indices <> List.length patterns ||
                           List.length patterns <> List.length informative
                        then
                          internal_error
                            "constructor result indices do not align with the scrutinee occurrence"
                        else
                          List.exists2
                            (fun (actual, keep) pattern ->
                               keep && rigid_clash (List.rev vars) actual pattern)
                            (List.combine indices informative) patterns
                   in
                   let rec split_scrutinee acc = function
                     | [] -> internal_error "case scrutinee is absent from the normalized context"
                     | (name, _) :: vars_after when name = scrutinee ->
                        (List.rev acc, vars_after)
                     | var :: vars2 -> split_scrutinee (var :: acc) vars2
                   in
                   let vars_before, vars_after = split_scrutinee [] vars in
                   let prepare_branch cname =
                     let (indices, informative) = branch_indices in
                     let (args, patterns, pattern, branch_body) =
                       prepare_case_branch vars indname params params_num constrs
                         branches indices informative cname
                     in
                     let subst_scrutinee_type (name, ty) = (name, substvar scrutinee pattern ty) in
                     let lhs2 = substvar scrutinee pattern lhs
                     and body2 = substvar scrutinee pattern branch_body
                     and axname2 = Atp_names.suffixed axname (short_name cname)
                     and vars2 = vars_before @ args @ List.map subst_scrutinee_type vars_after
                     in
                     (branch_clashes patterns, lhs2, vars2, axname2, body2)
                   in
                   (* Individual data equations need only their own telescope.
                      [prepare_branch] indexes the body in the full kernel order. *)
                   let prepared = List.filter_map
                       (fun c -> if Defhash.mem c then Some (prepare_branch c) else None)
                       constrs in
                   let prepared =
                     List.filter
                       (fun (clashes, _, _, axname2, _) ->
                          if clashes then log 2 ("case-branch-pruned: " ^ axname2);
                          not clashes)
                       prepared
                   in
                   iterM
                     (fun (_, lhs2, vars2, axname2, body2) ->
                        compile_case ?premise lhs2 vars2 axname2 body2)
                     prepared
                | _ ->
                   emit_case_link ?premise axname vars lhs indname matched_term
                     return_type raw_return_type params_num branches indty
                     (Coq_typing.check_prop (List.rev vars) case_body)
              in
              if opt_dependent_types then
                match
                  Coq_erasure.classify (List.rev vars) indname params
                with
                | Coq_erasure.CSubset {
                    carrier_idx; subset_args; index_formals = []; _
                  } ->
                   compile_case ?premise lhs vars axname
                     (collapse_subset_case ~matched_term ~vars ~constrs ~branches
                        subset_args carrier_idx)
                | Coq_erasure.CSubset { solved; _ } ->
                   (* An indexed refinement still collapses to its carrier at
                      every constructor occurrence, so the arguments its result
                      indices ford are the ones the equation would otherwise
                      lose. *)
                   regular_case ~collapses_solved_args:(solved <> []) ()
                | Coq_erasure.CEnum _ ->
                   (* Enum scrutinees (e.g. sumbool) need no special collapse;
                      split-form validity applies to the erased constructor tags,
                      while enum guards reuse the existing inversion scheme.
                      Their solved arguments are informative and therefore
                      survive in the translated pattern, so an unforded branch
                      equation stays coarse rather than inconsistent. *)
                   regular_case ~collapses_solved_args:false ()
                | Coq_erasure.CEmpty | Coq_erasure.CPropSingleton | Coq_erasure.CRegular ->
                   regular_case ~collapses_solved_args:false ()
              else
                regular_case ~collapses_solved_args:false ()
            end
         | _ -> internal_error "case scrutinee declaration is not inductive"
       end
    | Lam(vname, vtype, body2) ->
       if Coq_typing.check_prop (List.rev vars) vtype then
         compile_case ?premise lhs vars axname (subst_proof vname vtype body2)
       else
         compile_case ?premise (App(lhs, Var(vname))) (vars @ [ (vname, vtype) ]) axname body2
    | Fix(_) as fix_body ->
       (* The right-hand side is the ordinary value translation of the inner
          fix, reusing the existing fix_lifting machinery. *)
       emit_case_leaf ?premise axname vars lhs fix_body
    | body2 ->
       emit_case_leaf ?premise axname vars lhs body2
  in
  match tm with
  | Cast(Const("$Proof"), _) | Const("$Proof") ->
     return (Const("$Proof"))
  | Case(indname, _, _, _, _, _) ->
     let fname =
       if name0 = "" then Atp_names.case_name indname (unique_id ()) else name0
     in
     let axname = if name0 = "" then fname else axname0 in
     convert (List.rev fvars) (mk_long_app (Const(fname)) (mk_vars fvars))
     >>= fun replacement ->
     compile_case (mk_long_app replacement (mk_vars lvars)) (fvars @ lvars) axname tm >>
     return replacement
  | _ -> internal_error "expected case expression"

(*****************************************************************************************)
(* Convert definitions to axioms *)

(* Invariant: there is no variable covering in `tm'; the variables
   from ctx are pairwise distinct and they do not occur bound in `tm'.
   An [is_membership_candidate] is translated as any other term, with the
   membership definition of its instance added: a guard elsewhere may state
   the membership in it by the atom [$HasType(x, T)], as a polymorphic guard
   instantiated at it does, and the definition gives the atom its meaning.
   A candidate converted to a term that mentions a lift minted apart
   ([converted_apart]) gets no definition: its instance is one that no
   guard can share, so the definition would not be used. *)
and convert ctx tm =
  match tm with
  | App(_) | Const(_) when is_membership_candidate tm ->
     convert_bare ctx tm >>= fun tm1 ->
     begin if converted_apart tm tm1 then return ()
       else add_occurrence_definition ctx tm end >>
     return tm1
  | _ ->
     convert_bare ctx tm

(* [convert] without the membership definition of [tm]. *)
and convert_bare ctx tm =
  debug 3 (fun () -> print_header "convert" tm ctx);
  match tm with
  | Quant(op, binder) ->
     convert_quant ctx op binder prop_to_formula
  | Equal(x, y) ->
     convert_term ctx x >>= fun x1 ->
     convert_term ctx y >>= fun x2 ->
     return (Equal(x1, x2))
  | App(App(Const(c), x), y) when is_bin_logop c ->
      prop_to_formula ctx x >>= fun x2 ->
      prop_to_formula ctx y >>= fun y2 ->
      assert (x2 <> Const("$Proof"));
      assert (y2 <> Const("$Proof"));
      return (App(App(Const(c), x2), y2))
  | App(Const("~"), x) ->
      prop_to_formula ctx x >>= fun x2 ->
      assert (x2 <> Const("$Proof"));
      return (App(Const("~"), x2))
  | App(App(Const("$HasType"), x), y) ->
      convert ctx x >>= fun x2 ->
      make_guard ctx y x2
  | App(_) ->
      let convert_extra_app base extras =
        let rec hlp acc = function
          | [] -> return acc
          | arg :: args ->
             if acc = Const("$Proof") then
               return (Const("$Proof"))
             else
               convert_term ctx arg >>= fun arg2 ->
               if arg2 = Const("$Proof") then
                 hlp acc args
               else
                 hlp (App(acc, arg2)) args
        in
        hlp base extras
      in
      let subset_constructor_spine () =
        let align_actuals cargs args =
          let is_prop_formal formals actuals ty =
            try Coq_typing.check_prop ctx (simpl (subst_params (List.rev formals) (List.rev actuals) ty))
            with _ -> false
          in
          let required_nonprop_count formals actuals rest_formals =
            let rec count formals actuals acc = function
              | [] -> acc
              | (formal_name, formal_ty) :: formals2 ->
                 if is_prop_formal formals actuals formal_ty then
                   count ((formal_name, formal_ty) :: formals) (Const("$Proof") :: actuals) acc formals2
                 else
                   count ((formal_name, formal_ty) :: formals) (Var formal_name :: actuals) (acc + 1) formals2
            in
            count formals actuals 0 rest_formals
          in
          let rec hlp formals actuals rest_formals rest_args =
            match rest_formals with
            | [] -> (List.rev actuals, rest_args)
            | (formal_name, formal_ty) :: formals2 ->
               let formal_ty = simpl (subst_params (List.rev formals) (List.rev actuals) formal_ty) in
               let formal_is_prop =
                 try Coq_typing.check_prop ctx formal_ty with _ -> false
               in
               begin match rest_args with
               | arg :: args2 ->
                  if formal_is_prop &&
                       not (proof_like_after_erasure ctx arg) &&
                       List.length rest_args <=
                         required_nonprop_count
                           ((formal_name, formal_ty) :: formals)
                           (Const("$Proof") :: actuals)
                           formals2
                  then
                    (* [type_to_guard] prunes proof binders from the term spine.
                       Keep a placeholder in the aligned spine so later
                       informative arguments retain their constructor positions
                       before subset constructors are erased to their carrier. *)
                    hlp ((formal_name, formal_ty) :: formals) (Const("$Proof") :: actuals) formals2 rest_args
                  else
                    hlp ((formal_name, formal_ty) :: formals) (arg :: actuals) formals2 args2
               | [] ->
                  if formal_is_prop then
                    hlp ((formal_name, formal_ty) :: formals) (Const("$Proof") :: actuals) formals2 []
                  else
                    (List.rev actuals, [])
               end
          in
          hlp [] [] cargs args
        in
        try
          match flatten_app tm with
          (* The type of any other constant is not evaluated: this runs at
             every prefix of a spine, and the eliminator of a large
             enumeration has an argument per constructor. *)
          | Const cname, args
               when Option.bind (Defhash.source cname)
                      Hh_term.constructor_inductive <> None ->
             let (target, _, cargs) = Coq_typing.destruct_type_app (coqdef_type (Defhash.find cname)) in
             begin
               match target with
               | Const indname ->
                  begin
                    match Defhash.find indname with
                    | (_, IndType(_, constrs, params_num), _, _) when List.mem cname constrs && List.length args >= params_num ->
                       let params = Hhlib.take params_num args in
                       begin
                         match
                           Coq_erasure.classify ctx indname params
                         with
                         | Coq_erasure.CSubset
                             { carrier_idx; subset_args; solved; index_formals; _ } ->
                            (* The retained telescope reaches a solved argument
                               through the index formal that fords it.  A
                               constructor application has the argument itself
                               and no occurrence type to read the index from, so
                               the ordinary telescope is what aligns the actual
                               spine and eta-expands the missing fields. *)
                            let cargs =
                              Hhlib.take params_num cargs @
                                Coq_erasure.unford_telescope index_formals solved
                                  subset_args
                            in
                            let actuals, extras = align_actuals cargs args in
                            let carrier_pos = params_num + carrier_idx in
                            if List.length actuals > carrier_pos then
                              Some (`Carrier (List.nth actuals carrier_pos, extras))
                            else
                              Some (`UnderApplied (cname, args, cargs))
                         | _ -> None
                       end
                    | _ -> None
                  end
               | _ -> None
             end
          | _ -> None
        with _ -> None
      in
      let eta_expand_subset_constructor cname args cargs =
        let provided = List.length args in
        let missing = Hhlib.drop provided cargs in
        let rec build actuals = function
          | [] -> mk_long_app (Const cname) actuals
          | (formal_name, formal_ty) :: rest ->
             let var_name = refresh_varname formal_name in
             let previous_formals = Hhlib.take (List.length actuals) cargs in
             let var_ty = simpl (subst_params previous_formals actuals formal_ty) in
             Lam(var_name, var_ty, build (actuals @ [Var var_name]) rest)
        in
        build args missing
      in
      begin match erase_transport_head tm with
      | Some tm2 -> convert ctx tm2
      | None ->
      begin match erase_false_rect_type_arg ctx tm with
      | Some tm2 -> convert ctx tm2
      | None ->
      begin
      match if opt_dependent_types then subset_constructor_spine () else None with
      | Some (`Carrier (carrier_arg, extras)) ->
         (* Refinement occurrence collapse: subset constructors erase to
            their carrier at each occurrence.  Trailing applications are
            preserved on the translated carrier. *)
         convert ctx carrier_arg >>= fun carrier ->
         convert_extra_app carrier extras
      | Some (`UnderApplied (cname, args, cargs)) ->
         (* Under-applied subset constructors are eta-expanded and then lifted;
            the lifted symbol's equation may look like a bridge [F x = x],
            which is legitimate only because it is generated at this partial
            application occurrence by the same refinement-collapse rule. *)
         remove_lambda ctx (eta_expand_subset_constructor cname args cargs)
      | None ->
      begin
      match tm with
      | App(x, y) ->
      convert ctx x >>= fun x2 ->
      if x2 = Const("$Proof") then
        return (Const("$Proof"))
      else
        convert_term ctx y >>= fun y2 ->
        if y2 = Const("$Proof") then
          return x2
        else
          return (App(x2, y2))
      | _ -> failwith "convert: app"
      end
      end
      end
      end
  | Lam(_) ->
      remove_lambda ctx tm
  | Case(_) ->
      remove_case ctx tm
  | Cast(Const("$Proof"), _) ->
      return (Const("$Proof"))
  | Cast(_) ->
      remove_cast ctx tm
  | Fix(_) ->
      remove_fix ctx tm
  | Let(_) ->
      remove_let ctx tm
  | Prod(_) ->
      if Coq_typing.check_prop ctx tm then
        prop_to_formula ctx tm
      else
        remove_type ctx tm
  | SortProp ->
      return (Const("Prop"))
  | SortSet ->
      return (Const("Set"))
  | SortType ->
      return (Const("Type"))
  | Var(name) ->
      if Coq_typing.check_proof_var ctx name then
        return (Const("$Proof"))
      else
        return (Var(name))
  | Const(_) ->
      return tm
  | IndType(_) ->
      failwith "convert"

and convert_quant ctx op (name, ty, body) convert_body =
  assert (ty <> type_any);
  let mk = if op = "!" then mk_impl else mk_and in
  if Coq_typing.check_prop ctx ty then
    prop_to_formula ctx ty >>= fun guard ->
    convert_body ctx (subst_proof name ty body) >>= fun formula ->
    return (mk guard formula)
  else
    let ctx = (name, ty) :: ctx in
    make_guard ctx ty (Var name) >>= fun guard ->
    convert_body ctx body >>= fun formula ->
    return (Quant(op, (name, type_any, mk guard formula)))

and convert_term ctx tm =
  debug 3 (fun () -> print_header "convert_term" tm ctx);
  if proof_like_after_erasure ctx tm then
    return (Const("$Proof"))
  else if lifts_proposition ctx tm then
    let name = unshared_lift (Atp_names.prop_name (unique_id ()))
    in
    let fvars = get_fvars ctx tm
    in
    convert ctx (mk_long_app (Const(name)) (mk_vars fvars)) >>= fun tm2 ->
    close fvars
      begin fun ctx ->
        convert ctx tm >>= fun r ->
        return (mk_equiv tm2 r)
      end >>= fun r ->
    add_axiom (mk_axiom name r) >>
    return tm2
  else
    convert ctx tm

and prop_to_formula ctx tm =
  debug 3 (fun () -> print_header "prop_to_formula" tm ctx);
  match tm with
  | Prod(vname, ty1, ty2) ->
     if Coq_typing.check_prop ctx ty1 then
       prop_to_formula ctx ty1 >>= fun tm1 ->
       prop_to_formula ctx (subst_proof vname ty1 ty2) >>= fun tm2 ->
       return (mk_impl tm1 tm2)
     else
       make_guard ((vname, ty1) :: ctx) ty1 (Var(vname)) >>= fun tm1 ->
       prop_to_formula ((vname, ty1) :: ctx) ty2 >>= fun tm2 ->
       return (mk_forall vname type_any (mk_impl tm1 tm2))
  | _ ->
     convert_bare ctx tm

(* `x' does not get converted.  The guard at an enumeration or a subset is
   the membership atom [$HasType(x, T)] of its instance, with the definition
   of the instance ([membership_definition]).  The expanded guard is the
   disjunction of the alternatives of the type, and as an antecedent it
   multiplies the clauses of every formula it occurs in by their number,
   where the atom costs one literal and its definition is stated once per
   problem.  Met where its own definition is being built, an instance has its
   atom, which makes the definition recursive.  Where no definition can speak
   of the atom ([instance_atom]), the guard is expanded one level in place,
   the instance standing as defined, so that its nested guards are not
   expanded again; where [shrinks_chain] does not allow that, it is the
   typing atom. *)
and guard_leaf ctx ty x =
  debug 3 (fun () -> print_header_nonl "guard_leaf" ty ctx; print_coqterm x; print_newline ());
  match expanded_occurrence ctx ty with
  | Some (indname, params, indices,
          (Coq_erasure.TSubset | Coq_erasure.TEnum), _) as occurrence ->
     let instance = guard_instance ctx indname params in
     instance_atom ctx x instance indname params indices >>= begin function
     | Some atom -> return atom
     | None when shrinks_chain instance ->
        defining_guard instance None
          (fun () -> expand_guard_leaf ctx ty x occurrence)
     | None ->
        expand_guard_leaf ctx ty x None
     end
  | occurrence ->
     expand_guard_leaf ctx ty x occurrence

(* The membership atom [$HasType(x, T)] of [x] at the type [T] of
   [indname params indices], at the [guard_instance] [instance], with the
   definition of [instance] among the axioms, or [None] where [T] is not
   converted to a shared term, as for a parameter that is a proposition: no
   definition can speak of the atom, and the conversion is retracted.  The
   type is converted without the hook of [convert], which would ask for the
   same definition. *)
and instance_atom ctx x instance indname params indices =
  match
    tentatively (fun () ->
      let ty = mk_long_app (Const indname) (params @ indices) in
      let ty1 = convert_bare ctx ty in
      if converted_apart ty (fst ty1) then None else Some ty1)
  with
  | Some ty1 ->
     ty1 >>= fun ty1 ->
     membership_definition instance >>
     return (Some (mk_hastype x ty1))
  | None ->
     return None

(* The guard at [ty] of [x] for the [expanded_occurrence] [occurrence] of
   [ty], one level, or the typing atom when that is [None]: the body of a
   membership definition, or a guard expanded in place where no definition
   can speak of the atom ([guard_leaf]).  Its nested guards are stated as
   [guard_leaf] states them. *)
and expand_guard_leaf ctx ty x occurrence =
  let fallback () =
    convert_bare ctx ty >>= fun ty1 ->
    return (mk_hastype x ty1)
  in
  let formulas ctx = mapM (prop_to_formula ctx) in
  let internal_error msg = internal_error ("indexed guard " ^ msg) in
  let nth_index indices pos =
    try List.nth indices pos with Failure _ ->
      internal_error "refers to an index outside the occurrence telescope"
  in
  let instantiate formals indices tm =
    if List.length formals <> List.length indices then
      internal_error "instantiates a telescope at the wrong index arity"
    else
      simpl (Coq_erasure.instantiate formals indices tm)
  in
  (* Instantiate a retained constructor telescope from left to right.  Every
     local argument of an enum is either solved by an occurrence index or is an
     erased proof; a subset additionally has its one residual carrier.  Keeping
     an explicit substitution environment is important for dependent
     telescopes: proof casts use the already-instantiated types of preceding
     arguments, rather than a second constructor destruction with unrelated
     binder names.  [substvar] is capture-avoiding, so occurrence variables are
     safe even when source binders reuse their printed names. *)
  let prepare_telescope formals indices solved residuals proof_names args =
    let rec prepare env acc = function
      | [] -> (List.rev acc, env)
      | (name, ty) :: args2 ->
         let ty = subst_occurring env (instantiate formals indices ty) in
         let value =
           match Hhlib.massoc name solved with
           | Some pos -> nth_index indices pos
           | None ->
              begin match Hhlib.massoc name residuals with
              | Some value -> value
              | None when List.mem name proof_names -> mk_proof_cast ty
              | None -> internal_error "has an unaccounted constructor argument"
              end
         in
         prepare ((name, value) :: env) ((name, ty, value) :: acc) args2
    in
    prepare [] [] args
  in
  let prepare_term formals indices env tm =
    simpl (subst_occurring env (instantiate formals indices tm))
  in
  let index_equations formals indices env eqs =
    List.map
      (fun (pos, pattern) ->
         mk_eq (nth_index indices pos)
           (prepare_term formals indices env pattern))
      eqs
  in
  match occurrence with
    | None ->
       fallback ()
    | Some (_, _, indices, _, lazy (Coq_erasure.CSubset {
        carrier_idx; carrier_name; subset_args; prop_args; solved; index_eqs;
        index_formals
      })) ->
       (* A refinement guard is the carrier guard conjoined with the
          translated payload and residual result-index equations.  The
          retained named telescope lets solved arguments, erased proofs and
          the carrier be substituted coherently through dependent payloads. *)
       convert ctx x >>= fun carrier ->
       let proof_names = List.map fst prop_args in
       let prepared, env =
         prepare_telescope index_formals indices solved
           [carrier_name, carrier] proof_names subset_args
       in
       let carrier_ty =
         try
           let (_, ty, _) = List.nth prepared carrier_idx in ty
         with Failure _ ->
           internal_error "subset carrier is outside its constructor telescope"
       in
       make_guard ctx carrier_ty carrier >>= fun carrier_guard ->
       formulas ctx
         (List.map
            (fun (_, prop_ty) ->
               prepare_term index_formals indices env prop_ty)
            prop_args) >>= fun payloads ->
       formulas ctx
         (index_equations index_formals indices env index_eqs) >>= fun equations ->
       return (join_right mk_and (carrier_guard :: payloads @ equations))
    | Some (_, params, indices, _, lazy (Coq_erasure.CEnum enum)) ->
       let one_ctor ctor =
         let proof_names =
           List.map fst ctor.Coq_erasure.enum_payloads
         in
         let prepared, env =
           prepare_telescope enum.Coq_erasure.enum_index_formals indices
             ctor.Coq_erasure.enum_solved [] proof_names
             ctor.Coq_erasure.enum_args
         in
         let args = List.map (fun (_, _, value) -> value) prepared in
         convert ctx
           (mk_long_app (Const ctor.Coq_erasure.enum_name) (params @ args))
           >>= fun tag ->
         formulas ctx
           (List.map
              (fun (_, payload_ty) ->
                 prepare_term enum.Coq_erasure.enum_index_formals indices env
                   payload_ty)
              ctor.Coq_erasure.enum_payloads) >>= fun payloads ->
         formulas ctx
           (index_equations enum.Coq_erasure.enum_index_formals indices env
              ctor.Coq_erasure.enum_index_eqs) >>= fun equations ->
         return (join_right mk_and (mk_eq x tag :: payloads @ equations))
       in
       (* A CEnum guard reuses the existing inversion scheme as a self-contained
          disjunction of constructor tags, payload formulas and instantiated
          result-index equations; non-guard occurrences still use the ordinary
          declaration-level inversion axiom. *)
       mapM one_ctor enum.Coq_erasure.enum_constructors >>= fun fs ->
       return (match fs with [] -> Const("$False") | _ -> join_right mk_or fs)
    | Some (_, _, _, _, lazy Coq_erasure.CEmpty) ->
       (* The guard for an empty classified type is false, matching the
          zero-constructor inversion scheme. *)
       return (Const("$False"))
    | Some (_, _, _, _,
            lazy (Coq_erasure.CPropSingleton | Coq_erasure.CRegular)) ->
       internal_error "received a non-expandable classification"

(* `x' does not get converted *)
and make_guard ctx ty x =
  debug 3 (fun () -> print_header_nonl "make_guard" ty ctx; print_coqterm x; print_newline ());
  match ty with
  | Prod(_) ->
     if opt_type_lifting then
       remove_type ctx ty >>= fun ty1 ->
       return (mk_hastype x ty1)
     else
       (* refresh_bvars is necessary here to correctly translate
          e.g. Prod(x, Prod(x, ty1, ty2), ty3) *)
       type_to_guard ctx (refresh_bvars ty) x
  | _ ->
     guard_leaf ctx ty x

(* `x' does not get converted *)
and type_to_guard ctx ty x =
  debug 3 (fun () -> print_header_nonl "type_to_guard" ty ctx; print_coqterm x; print_newline ());
  match ty with
  | Prod(vname, ty1, ty2) ->
     if Coq_typing.check_prop ctx ty1 then
       prop_to_formula ctx ty1 >>= fun tm1 ->
       (* Prop domains use pruned arity: proof arguments are formulas, not term
          arguments, so [x] is deliberately left unapplied across the implication,
          matching the erased program occurrence. *)
       type_to_guard ctx (subst_proof vname ty1 ty2) x >>= fun tm2 ->
       return (mk_impl tm1 tm2)
     else
       make_guard ((vname, ty1) :: ctx) ty1 (Var(vname)) >>= fun tm1 ->
       type_to_guard ((vname, ty1) :: ctx) ty2 (App(x, (Var(vname)))) >>= fun tm2 ->
       return (mk_forall vname type_any (mk_impl tm1 tm2))
  | _ ->
     guard_leaf ctx ty x

and make_fol_forall ?(convert_body=prop_to_formula) ctx vars tm =
  let rec hlp ctx vars tm =
    match vars with
    | (name, ty) :: vars2 ->
      if Coq_typing.check_prop ctx ty then
        hlp ((name, ty) :: ctx) vars2 (subst_proof name ty tm)
      else
        hlp ((name, ty) :: ctx) vars2 tm >>= fun r ->
        return (mk_forall name type_any r)
    | [] ->
      convert_body ctx tm
  in
  hlp ctx vars tm

and make_fol_forall_keep_prop_premises ctx vars tm =
  let rec hlp ctx vars tm =
    match vars with
    | (name, ty) :: vars2 ->
       if Coq_typing.check_prop ctx ty then
         prop_to_formula ctx ty >>= fun premise ->
         hlp ((name, ty) :: ctx) vars2 (subst_proof name ty tm) >>= fun r ->
         return (mk_impl premise r)
       else
         hlp ((name, ty) :: ctx) vars2 tm >>= fun r ->
         return (mk_forall name type_any r)
    | [] ->
       prop_to_formula ctx tm
  in
  hlp ctx vars tm

and make_guarded_forall ctx vars cont =
  binder_guards ctx vars >>= fun (guards, ctx) ->
  cont ctx >>= fun r ->
  return
    (List.fold_right
       (fun (name, guard) r -> mk_forall name type_any (mk_impl guard r))
       guards r)

(* The guard of each of the variables [vars] bound after [ctx], in the
   context that binds it and the variables before it, translated in the
   order of [vars], with the context that binds them all.  The guard of a
   proof is its proposition, a formula, which has no term to stand as the
   type of a typing atom. *)
and binder_guards ctx vars =
  match vars with
  | (name, ty) :: vars2 ->
     let ctx = (name, ty) :: ctx in
     begin
       if Coq_typing.check_prop ctx ty then prop_to_formula ctx ty
       else make_guard ctx ty (Var(name))
     end >>= fun guard ->
     binder_guards ctx vars2 >>= fun (guards, ctx) ->
     return ((name, guard) :: guards, ctx)
  | [] ->
     return ([], ctx)

and close vars cont =
  if !opt_closure_guards then
    make_guarded_forall [] vars cont
  else
    let rec hlp ctx vars =
      match vars with
      | (name, ty) :: vars2 ->
         begin
           hlp ((name, ty) :: ctx) vars2 >>= fun r ->
           return (mk_forall name type_any r)
         end
      | [] ->
         cont ctx
    in
    hlp [] vars

(* Validate an application by translating it first and reading the actual
   retained spine; syntactic proof tests are only approximations of the
   conversion path and must never authorize an equation or schema reuse. *)
and translate_schema_application ctx schema_name schema_ctx subst =
  let candidate = convert ctx (mk_long_app (Const schema_name) subst) in
  match flatten_app (fst candidate) with
  | Const name, args
      when name = schema_name && List.length args = retained_context_arity schema_ctx ->
     Some candidate
  | _ -> None

and remove_lambda ctx tm =
  debug 3 (fun () -> print_header "remove_lambda" tm ctx);
  (* Set when the value returned below names an already-registered lift instead
     of minting one, so that the dependencies collected on the way are not
     attributed to that shared symbol; see [with_lift_dependencies]. *)
  let reuses_lift = ref false in
  with_lift_dependencies ~reuses_lift (fun () ->
    let key = Hashing.canonical_key ctx tm in
    let cctx = Hashing.key_context key
    and ctm = Hashing.key_term key in
    (* The link is looked up before the lift minted below registers itself, so
       that lift cannot match itself.  It is computed once here and shared by
       both the instance-reuse path and the minting path.  Deferred because an
       exact cache hit needs no link at all, and the lookup is a registry scan
       over every lambda lift examined so far: forcing it eagerly would pay
       that scan once per lambda occurrence instead of once per minted lift.
       Every path that does need it forces it before anything registers. *)
    let link = lazy (Hashing.find_lift_link "lam" cctx ctm) in
    (* When a lambda is a syntactic instance of a schema available in this
       declaration, applying the schema symbol to the matching substitution
       names exactly the same Coq term.  Reuse is authorized only after that
       candidate application has gone through the real conversion path and its
       retained arity has been checked.  A rejected attempt contributes neither
       axioms nor ownership/structural-delivery effects. *)
    let reuse_instance () =
      match Lazy.force link with
      | Some link when not link.Hashing.ll_new_is_schema &&
                       Lift_owners.mem link.Hashing.ll_name !translation_owner &&
                       binder_erasure_profile cctx ctm =
                         binder_erasure_profile link.Hashing.ll_ctx link.Hashing.ll_tm ->
         let schema_key =
           Hashing.canonical_pair_key link.Hashing.ll_ctx link.Hashing.ll_tm
         in
         begin match Hashing.find_key "" coqterm_hash schema_key with
         | None -> None
         | Some cached ->
            let (candidate, speculation) =
              speculate_translation (fun () ->
                translate_schema_application cctx link.Hashing.ll_name
                  link.Hashing.ll_ctx link.Hashing.ll_subst)
            in
            begin match candidate with
            | None ->
               discard_speculation speculation;
               None
            | Some candidate ->
               commit_speculation speculation;
               reuses_lift := true;
               let value = cached >> candidate in
               (* Cache the instance under its own key, so a further occurrence
                  of the same lambda is an exact hit instead of re-running the
                  registry scan and the speculative translation -- which would
                  also make reuse depend on the registry's examination cap.

                  Only when the speculation contributed no dependencies: an
                  exact hit re-translates nothing, so all it can deliver is the
                  theory recorded for its head symbol.  Since a reusing
                  occurrence must not extend that symbol's entry, caching an
                  instance whose arguments did contribute structural
                  dependencies would silently under-deliver them on replay.
                  Such instances keep re-speculating per occurrence.

                  [value] is built over [Hashing.key_context key] and is stored
                  before any [lift_key] renaming, as [insert_key] requires. *)
               if speculation.spec_dependencies = [] then
                 Hashing.insert_key "" coqterm_hash key value;
               record_bundle_owners value;
               Some (Hashing.lift_key coqterm_hash key value)
            end
         end
      | _ -> None
    in
    let reuse =
      match Hashing.find_key "" coqterm_hash key with
      | Some cached ->
         (* Replaying the complete cached bundle makes its symbols available
            to this owner.  Record the pairs after constructing that replay, so
            a later schema instance in the same declaration is order-independent
            across earlier owners of the same cache entry. *)
         reuses_lift := true;
         let result = Hashing.lift_key coqterm_hash key cached in
         begin match fst (flatten_app (fst result)) with
         | Const name -> Translation_effects.lift_owner name !translation_owner
         | _ -> ()
         end;
         record_bundle_owners cached;
         Some result
      | None -> reuse_instance ()
    in
    match reuse with
    | Some result -> result
    | None ->
    Hashing.find_or_insert_key "" coqterm_hash key
      begin fun cctx ctm ->
        let name = Atp_names.lam_name (unique_id ())
        in
        (* A lambda lift's definition equation relates [name] and its body only
           when both are applied to the lambda-bound arguments; the unapplied
           object this returns is not identified by it, and identifying two
           pointwise equal functions in general needs functional
           extensionality.  A link equation is not that: it says the two lifts'
           canonical terms are related by syntactic instantiation, so the two
           symbols name one and the same Coq lambda term.  Like the type-lift
           links it is true by construction, and needs no extensionality --
           provided the two symbols take the same number of arguments, which
           [add_link_axiom] checks, matching being syntactic on the unerased
           term while arity is settled after erasure.

           [link] is computed above, before this lift registers itself below,
           so this lift cannot match itself.  Reaching here means the reuse
           attempt already forced it, so this is the memoized value. *)
        count_lift "lam" "minted";
        lambda_lifting [] name name (ctx_to_vars cctx) [] ctm >>= fun result ->
        (* [lambda_lifting] does not always name the lift [name]: a [Fix] body
           it delegates to [fix_lifting] and a [Case] body to [case_lifting],
           which mint their own symbols, and only its [emit_definition_equation]
           paths return [name] applied to the lift's context.  An equation about
           [name] is meaningful only in that last case, so read the head of what
           was actually returned rather than predicting it from the body's shape
           -- a [Fix] does come back under [name] when [fix_lifting] reaches its
           own [lambda_lifting] for the selected component.  With an empty
           context the result is the bare [Const name]. *)
        match fst (flatten_app result) with
        | Const cname when cname = name ->
           count_lift "lam" (link_outcome (Lazy.force link));
           Hashing.register_lift "lam" name cctx ctm;
           Translation_effects.lift_owner name !translation_owner;
           add_link_axiom name cctx ctm (Lazy.force link) >>
           return result
        | _ ->
           count_lift "lam" "unnamed";
           return result
      end)

and remove_case ctx tm =
  debug 3 (fun () -> print_header "remove_case" tm ctx);
  with_lift_dependencies (fun () ->
    find_or_insert_case (case_occurrence_key ctx tm) ctx tm
      begin fun cctx ctm ->
        (* [case_lifting] mints its symbols internally, so the diagnostic
           identifies the entry by a fresh number of its own, which only
           tells registry entries apart. *)
        record_lift_stats "case" (unique_id ()) cctx ctm;
        case_lifting [] "" "" (ctx_to_vars cctx) [] ctm
      end)

and remove_cast ctx tm =
  debug 3 (fun () -> print_header "remove_cast" tm ctx);
  match tm with
  | Cast(trm, ty) ->
      let fname = unshared_lift (Atp_names.cast_name (unique_id ()))
      in
      let (def, occurrence) = lift_definition ctx fname trm ty
      in
      convert ctx occurrence >>= fun tm2 ->
      if coqdef_sort def <> SortProp then
        add_def_eq_axiom def >>
        return tm2
      else
        return (Const("$Proof"))
  | _ ->
      failwith "remove_cast"

and remove_fix ctx tm =
  debug 3 (fun () -> print_header "remove_fix" tm ctx);
  with_lift_dependencies (fun () ->
    Hashing.find_or_insert coqterm_hash ctx tm
      begin fun cctx ctm ->
        record_lift_stats "fix" (unique_id ()) cctx ctm;
        fix_lifting [] "" "" (ctx_to_vars cctx) [] ctm
      end)

and remove_let ctx tm =
  debug 3 (fun () -> print_header "remove_let" tm ctx);
  match tm with
  | Let(value, (name, ty, body)) ->
      let name2 = unshared_lift (Atp_names.let_name name (unique_id ()))
      in
      let (def, val2) = lift_definition ctx name2 value ty
      in
      Defhash.add def;
      begin
        if coqdef_sort def <> SortProp then
          add_def_eq_axiom def
        else
          return ()
      end >>
      convert ctx (simple_subst name val2 body)
  | _ ->
      failwith "remove_let"

and remove_type ctx ty =
  debug 3 (fun () -> print_header "remove_type" ty ctx);
  (* A non-dependent product with a non-Prop domain is translated structurally,
     as an application of the single former [$_arrow], instead of being lifted
     to a constant minted per occurrence shape.  Two occurrences of one arrow
     type then denote the same term up to their arguments -- a goal-side
     [A -> B] over local constants and a premise-side one under [forall A B]
     unify directly -- whereas per-occurrence names left them unrelated, with
     nothing to bridge them since the unfolding axiom is only an implication.
     Prop domains keep the lifted name: [type_to_guard] prunes proof binders
     from the term spine, so [P -> B] is not a function object and its
     unfolding is not the one [$_arrow] stands for.  Dependent products have
     no canonical former yet. *)
  let eligible = is_arrow ctx ty
  in
  with_lift_dependencies (fun () ->
    Hashing.find_or_insert coqterm_hash ctx ty
      begin fun cctx cty ->
        record_type_lift_shape eligible cctx cty;
        match cty with
        | Prod(_, ty1, ty2) when eligible ->
           (* The subject is converted once and used both as the result and as
              the axiom's subject: converting it twice could mint two different
              symbols for a lift inside it that is not hash-consed.  Bind the
              conversion here rather than passing it on unbound and using it
              again: a translation is a computation that emits axioms, so using
              one twice runs it twice, and since the domain and codomain of an
              arrow are themselves translated through this branch, the doubling
              compounds to 2^n on a telescope of n nested arrows. *)
           convert cctx (mk_long_app (Const("$_arrow")) [ty1; ty2]) >>= fun subject ->
           add_type_unfolding_axiom (Atp_names.arrow_name (unique_id ()))
             (ctx_to_vars cctx) cty (return subject) >>
           return subject
        | _ ->
           let name = Atp_names.type_name (unique_id ())
           and vars = ctx_to_vars cctx
           in
           let link = link_lift "type" name cctx cty in
           (* The instance's own unfolding axiom stays: the schema's axiom read
              through the link is sound but need not be the same statement,
              since [guard_leaf] classifies the unnormalized Coq type.  Both are
              individually true of the one object, so keeping both is correct. *)
           add_def_eq_type_axiom name name vars cty >>
           add_link_axiom name cctx cty link >>
           convert cctx (mk_long_app (Const(name)) (mk_vars vars))
      end)

(* A lifted symbol names a Coq term, so when one lift's term is a syntactic
   instance of another's the two symbols denote the same Coq object at the
   matching arguments and this equation is true by construction -- both sides
   are images of one Coq term.  Being an equality it bridges in both
   directions, which the unfolding axiom cannot do: that one is only an
   implication (commit 951862d) and nothing else relates two names minted for
   the same type at two occurrence shapes.

   The equation is emitted inside the [mk] of the lift minted *second*, so it
   lives in that lift's monadic prepender and travels with it into every
   declaration which uses the lift.  A problem holding only one side is still
   sound: the absent side is then an alias with no axioms of its own.

   Uniformly, the equation is closed over the instance side's canonical
   context, applies the instance's symbol to that context's own variables and
   the schema's symbol to the matching substitution. *)
and add_link_axiom name cctx ctm link =
  match link with
  | None -> return ()
  | Some link when
      binder_erasure_profile cctx ctm
      <> binder_erasure_profile link.Hashing.ll_ctx link.Hashing.ll_tm ->
     (* The two lifts translate to symbols of different arities, so no equation
        between them at their own contexts is well-formed. *)
     Lift_stats.count "link.erasure_mismatch";
     return ()
  | Some link ->
     let open Hashing in
     let (inst_name, inst_ctx, schema_name, schema_ctx) =
       if link.ll_new_is_schema then
         (* the partner is the instance of the lift just minted *)
         (link.ll_name, link.ll_ctx, name, cctx)
       else
         (name, cctx, link.ll_name, link.ll_ctx)
     in
     let vars = ctx_to_vars inst_ctx in
     (* Matching is syntactic on unerased terms, so a surviving schema-context
        variable may be instantiated by a proof which conversion drops.  Run
        the same checked application path used by lambda schema reuse.  Its
        speculative side axioms and dependency deliveries are retained only if
        the translated spine has the symbol's real definition arity. *)
     let (rhs, speculation) =
       speculate_translation (fun () ->
         translate_schema_application inst_ctx schema_name schema_ctx link.ll_subst)
     in
     begin match rhs with
     | None ->
        discard_speculation speculation;
        Lift_stats.count "link.arg_erasure_mismatch";
        return ()
     | Some rhs ->
        commit_speculation speculation;
        (* Built through the same path [add_def_eq_type_axiom] uses, so arity
           and [$HasType] handling are unchanged. *)
        close vars
          begin fun ctx ->
            convert ctx (mk_long_app (Const(inst_name)) (mk_vars vars)) >>= fun lhs ->
            rhs >>= fun rhs ->
            return (mk_eq lhs rhs)
          end >>= fun r ->
        add_axiom (mk_axiom (Atp_names.link_name (unique_id ())) r)
     end

and add_def_eq_type_axiom axname name fvars ty =
  debug 2 (fun () -> print_header "add_def_eq_type_axiom" ty fvars);
  add_type_unfolding_axiom axname fvars ty
    (convert (vars_to_ctx fvars) (mk_long_app (Const(name)) (mk_vars fvars)))

(* [subject] is the translated object standing for the type [ty] -- a lifted
   constant applied to [fvars], or the canonical [$_arrow] application.  It is
   translated in the context [close] hands to the continuation below, which is
   [vars_to_ctx fvars] in either closure mode. *)
and add_type_unfolding_axiom axname fvars ty subject =
  debug 2 (fun () -> print_header "add_type_unfolding_axiom" ty fvars);
  let vname = "var_" ^ unique_id ()
  in
  close fvars
    begin fun ctx ->
      subject >>= fun tp ->
      (* The axiom quantifies [vname] over the inhabitants of [ty], so [ty] is
         its type: the guard is built in a context that binds it, as every
         subject of a guard must be bound in the context it is translated in. *)
      type_to_guard ((vname, ty) :: ctx) ty (Var(vname)) >>= fun guard ->
      (* [ty] is a function/product type, so [guard] is its extensional
         unfolding: [vname] applied across the domain lands in the codomain.
         Membership implies that behaviour, but the converse is unsound: over an
         empty domain the unfolding holds vacuously of every object, so an
         equivalence would let any term (e.g. a non-function) inhabit the arrow
         type, and a functional-extensionality premise would then collapse
         equality (deriving [$false] from ContradictoryAxioms).  The typing of
         genuine inhabitants is always asserted directly at their binder or
         [$_typeof_] axiom, so the forward implication alone loses no provable
         function application.  This holds for a canonical [$_arrow] subject
         exactly as for a lifted name: canonicalization changes which object the
         unfolding speaks about, never its direction or strength.

         All of that is about *products*.  [remove_type] is only ever reached on
         a product, so a non-product [ty] here is the body of a transparent
         type definition, and then [type_to_guard] falls through to
         [guard_leaf]: the guard is not an extensional unfolding but another
         membership statement at the body.  [tp] and [ty] are convertible (by
         delta), so the two memberships are equivalent and there is no domain
         to be empty: the axiom states the equivalence. *)
      let connective =
        match ty with
        | Prod(_) -> mk_impl
        | _ -> mk_equiv
      in
      let fla =
        mk_forall vname type_any (connective (mk_hastype (Var(vname)) tp) guard)
      in
      record_unfolding_sharing axname fvars tp fla;
      return fla
    end >>= fun r ->
  add_axiom (mk_axiom axname r)

(* The membership definition of a type [ty] that occurs as a term: that of
   its instance, where its guard is not [$HasType(x, T)] at a regular type. *)
and add_occurrence_definition ctx ty =
  match expanded_occurrence ctx ty with
  | Some (indname, params, _, _, _) ->
     membership_definition (guard_instance ctx indname params)
  | None ->
     return ()

(* The definition [forall fv is x. $HasType(x, I(ps, is)) <=> G(x)] of the
   membership atom of the [guard_instance] [instance], [I ps is], over its
   free variables [fv] and its indices [is]: [G] is the expansion of the guard
   one level, each nested guard stated as [guard_leaf] states it.  One
   instance has one definition, cached as the lifts are, whose symbol in the
   cache makes [with_lift_dependencies] replay its structural dependencies
   with it, and whose axioms are kept by its symbol ([definition_bundles]).
   An instance asked for while its definition is being built states the atom
   only: the definition is recursive, and the lifts and definitions built
   meanwhile carry its symbol among their dependencies, so that it is stated
   wherever they are ([Coq_transl.definition_dependencies]).  A definition
   asked for while others are being built, and not built before, is built only
   where [shrinks_chain] allows it; otherwise it is not stated, and its atom
   says nothing. *)
and membership_definition instance =
  let (cctx, cty) = instance in
  let key = Hashing.canonical_pair_key cctx cty in
  match List.assoc_opt instance !defining_guards with
  | Some symbol ->
     Option.iter Lift_dependencies.record symbol;
     return ()
  | None ->
     let cached = Hashing.find_key "member" coqterm_hash key <> None in
     if not (cached || shrinks_chain instance) then return () else
     let definition =
       with_lift_dependencies (fun () ->
         Hashing.find_or_insert_key "member" coqterm_hash key
           (fun cctx cty ->
              let name = Atp_names.member_name (unique_id ()) in
              defining_guard instance (Some name)
                (fun () -> add_membership_axiom name cctx cty) >>
              return (Const(name))))
     in
     (* A definition found in the cache has its bundle already, bound in the
        same scope as the cache entry. *)
     if not cached then begin match definition with
     | (Const(name), _) ->
        Hashing.bind_tentatively definition_bundles name
          (extract_axioms definition)
     | _ -> internal_error "membership definition without its symbol"
     end;
     definition >> return ()

(* The axiom [name] of the membership definition of the instance [cty] in
   [cctx].  Where a variable of [cctx] stands for a type or a type family,
   each variable is guarded by its type: the class of the instance is
   decided at the sort that [cctx] gives the variable ([wrap R] for
   [R : Prop] is an enumeration), and unguarded the definition would speak
   for [wrap nat] too, where [Wrap 0] and [Wrap 1] differ. *)
and add_membership_axiom name cctx cty =
  match expanded_occurrence cctx cty with
  | None -> internal_error "membership definition of a regular type"
  | occurrence ->
     let vars = ctx_to_vars cctx and vname = "var_" ^ unique_id () in
     begin if slice_binds_type cctx cty then make_guarded_forall [] vars
       else close vars end
       begin fun ctx ->
         convert_bare ctx cty >>= fun tp ->
         let ctx = (vname, cty) :: ctx in
         expand_guard_leaf ctx cty (Var(vname)) occurrence >>= fun guard ->
         return
           (mk_forall vname type_any
              (mk_equiv (mk_hastype (Var(vname)) tp) guard))
       end >>= fun fla ->
     add_axiom (mk_axiom name fla)

and add_def_eq_axiom (name, value, ty, srt) =
  debug 2 (fun () -> print_endline ("add_def_eq_axiom: " ^ name));
  let axname = Atp_names.def_name name
  and siblings () = Coq_erasure.fixpoint_siblings name
  in
  match value with
  (* A let or a cast with a free variable is defined by the function of its
     free variables ([lift_definition]), so it is lifted as a function. *)
  | Lam _ ->
     lambda_lifting ~siblings:(siblings ()) [] axname name [] [] value >>
     return ()
  | Fix _ ->
     fix_lifting ~siblings:(siblings ()) [] axname name [] [] value >>
     return ()
  | Case _ ->
     case_lifting [] axname name [] [] value >>= fun replacement ->
     begin
       match replacement with
       | Const(c) when c = name ->
          return ()
       | _ ->
          (* Anonymous occurrences are lifted to a dependency-applied symbol.
             Named definitions normally return [name] after emitting their
             equations; this bridge is retained for the remaining value forms. *)
          begin
            match ty with
            | SortProp ->
               prop_to_formula [] replacement >>= fun r ->
               add_axiom (mk_axiom axname (mk_equiv (Const(name)) r))
            | SortType | SortSet ->
               add_def_eq_type_axiom axname name [] replacement
            | _ ->
               convert [] replacement >>= fun r ->
               add_axiom (mk_axiom axname (mk_eq (Const(name)) r))
          end
     end
  | Const c when c = name ->
     return ()
  | _ ->
     match ty with
     | SortSet | SortType ->
        add_def_eq_type_axiom axname name [] value
     | SortProp ->
        prop_to_formula [] value >>= fun r ->
        add_axiom (mk_axiom axname (mk_equiv (Const(name)) r)) >>
        (* the definition also occurs in term position; see
           `opt_prop_def_term_eqs' *)
        if has_term_equation value then
          convert [] value >>= fun r2 ->
          add_axiom (mk_axiom (Atp_names.suffixed axname "term") (mk_eq (Const(name)) r2))
        else
          return ()
     | _ ->
        convert [] value >>= fun r ->
        add_axiom (mk_axiom axname (mk_eq (Const(name)) r))

let clear_problem () =
  Hashtbl.clear type_unfolding_hash;
  Hashtbl.clear definition_bundles
