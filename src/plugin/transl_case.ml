(* What the translation of a case expression reads of its scrutinee and its
   branches; no function here translates a term. *)

open Hammer_lib
open Coqterms
open Transl_state

(******************************************************************************)
(* Reachability of a branch *)

(* Declared constructor telescopes, keyed on the constructor name and holding
   what [destruct_type_app] returns for it: the whole declared type evaluated
   and every binder refreshed.  The rigid-clash recursion asks for the same
   telescope at every node it visits and at every occurrence it is run over,
   and the answer is a function of [Defhash] alone.  The names
   [refresh_varname] mints are unique for the life of a translation, so a
   telescope handed out twice is as capture-free as a freshly destructed one. *)
let constructor_formals_hash : (string, (string * coqterm) list) Hashtbl.t =
  Hashtbl.create 257

let constructor_formals cname =
  match Hashtbl.find_opt constructor_formals_hash cname with
  | Some formals -> formals
  | None ->
     let (_, _, cargs) =
       Coq_typing.destruct_type_app (coqdef_type (Defhash.find cname))
     in
     Hashtbl.add constructor_formals_hash cname cargs;
     cargs

(* Constructor applications are rigid only at constructor heads.  Equal heads
   may still clash in any corresponding informative argument, including
   parameters; a variable or any other non-constructor head is deliberately
   never unified.  Proof arguments are exempt: distinct proofs of a proposition
   are not discriminable in CIC, so a branch whose declared pattern differs
   from the occurrence only inside a proof subterm is still reachable and must
   not be pruned.  The constructor telescope decides which positions those are.

   Pruning is an optimization -- leaving a branch unpruned costs the prover one
   impossible equation, dropping a reachable one silently loses the goal -- so
   every way this can fail to decide answers `no clash'.  An unavailable
   telescope, a position [check_prop] cannot classify and an exhausted
   normalization budget all exempt the position instead of comparing it, and
   any exception escaping the recursion answers `no clash' outright.

   The two sides are head-normalized where they are compared rather than
   normalized in advance: the fuel is then spent only along the spine the
   comparison actually walks, which the declared pattern bounds, instead of
   over the whole of an index computed by a type-level function.  A head the
   budget did not reach is not a constructor, hence no clash. *)
let rigid_clash ctx u t =
  (* [Coq_typing.check_prop] answers `no' for a type whose head constant is
     absent from [Defhash] exactly as it does for a genuinely informative one:
     premise selection filters declarations out independently of the ones whose
     types mention them, and a declaration that is not there has no sort to
     read.  Everywhere else in the translation that uninformed `no' is the
     conservative answer; here it is the one that prunes, so a position the
     hash cannot vouch for joins the proofs. *)
  let rec sort_is_available ty =
    match ty with
    | Prod(_, _, ty2) -> sort_is_available ty2
    | _ -> match fst (flatten_app ty) with
           | Const c -> Defhash.mem c
           | _ -> true
  in
  let is_informative ty =
    sort_is_available ty &&
      (try not (Coq_typing.check_prop ctx ty)
       with e when Hammer_errors.recoverable e -> false)
  in
  let rec clash u t =
    match flatten_app (Coq_erasure.budgeted_whnf u),
          flatten_app (Coq_erasure.budgeted_whnf t) with
    | (Const c1, args1), (Const c2, args2)
         when Coq_typing.is_constructor c1 && Coq_typing.is_constructor c2 ->
       if c1 <> c2 then
         true
       else
         let rec some_pair_clashes formals xs ys =
           match xs, ys with
           | x :: xs2, y :: ys2 ->
              let (compare_here, formals2) =
                match formals with
                | (name, ty) :: formals2 ->
                   (is_informative ty,
                    List.map
                      (fun (n, t) ->
                         (n, if var_occurs name t then simple_subst name x t else t))
                      formals2)
                | [] -> (false, [])
              in
              (compare_here && clash x y) ||
                some_pair_clashes formals2 xs2 ys2
           | _ -> false
         in
         some_pair_clashes (constructor_formals c1) args1 args2
    | _ -> false
  in
  try clash u t with e when Hammer_errors.recoverable e -> false

(***************************************************************************************)
(* Case expressions: the scrutinee, the branches and the index conditions *)

let get_case_scrutinee_type indty rt params_num =
  let rec pom n tm =
    match tm with
    | Lam(_, ty, body) ->
       if n = 0 then ty else pom (n - 1) body
    | _ ->
       internal_error
         ("case return predicate is not eta-long: " ^ string_of_coqterm tm)
  in
  let n = List.length (Coq_typing.get_type_args indty) in
  if n < params_num then
    internal_error
      ("case predicate has fewer arguments than its parameters: " ^ string_of_coqterm rt)
  else
    pom (n - params_num) rt

let get_case_params indty rt params_num =
  let (_, tyargs) = flatten_app (get_case_scrutinee_type indty rt params_num) in
  if List.length tyargs < params_num then
    internal_error
      ("case predicate has fewer type arguments than its parameters: " ^
       string_of_coqterm rt)
  else
    Hhlib.take params_num tyargs

let rec get_case_branch cname cstrs brs =
  match cstrs, brs with
  | c :: cstrs2, b :: brs2 ->
     if c = cname then b else get_case_branch cname cstrs2 brs2
  | _ -> internal_error "case branch does not match constructor telescope"

(* Substituting a constructor argument away has to reach the types of the
   arguments that follow it: those types are carried into the [$Proof] casts
   that replace erased payloads, so an argument still mentioned there would
   be left with nothing to bind it.  [replacement] returns [None] for the
   arguments that stay. *)
let subst_telescope_args base_ctx args body replacement =
  let rec hlp ctx idx args body =
    match args with
    | [] -> body
    | (name, ty) :: args2 ->
       let (args2, body) =
         match replacement ctx idx ty with
         | None -> (args2, body)
         | Some value ->
            (List.map (fun (n, t) -> (n, simple_subst name value t)) args2,
             simple_subst name value body)
       in
       hlp ((name, ty) :: ctx) (idx + 1) args2 body
  in
  hlp base_ctx 0 args body

let subst_proof_args base_ctx args body =
  subst_telescope_args base_ctx args body
    (fun ctx _ ty ->
       if Coq_typing.check_prop ctx ty then Some (mk_proof_cast ty) else None)

let refresh_case_args vars args =
  let refresh_name used name =
    if List.mem name used then
      refresh_varname name
    else
      name
  in
  let subst_renamings renamings tm =
    List.fold_left
      (fun tm (name, name2) ->
         if name = name2 then tm else substvar name (Var name2) tm)
      tm renamings
  in
  let rec hlp used renamings acc args =
    match args with
    | [] -> List.rev acc
    | (name, ty) :: args2 ->
       let name2 = refresh_name used name in
       let ty2 = subst_renamings renamings ty in
       hlp (name2 :: used) ((name, name2) :: renamings) ((name2, ty2) :: acc) args2
  in
  hlp (List.map fst vars) [] [] args

(* Carry the renaming [refresh_case_args] performed on a constructor
   telescope over to terms expressed in the original binders -- the result
   index patterns, which must keep referring to the arguments the branch
   now binds. *)
let refresh_case_terms args0 args tms =
  List.map
    (fun tm ->
       List.fold_left2
         (fun tm (name, _) (name2, _) ->
            if name = name2 then tm else substvar name (Var name2) tm)
         tm args0 args)
    tms

(* The preparation every case branch shares, whichever equation shape the
   branch ends up in: the constructor telescope is refreshed away from the
   enclosing context, the arguments the occurrence indices ford are
   instantiated, the proof payloads of the branch body are erased and the
   constructor pattern is built from the resulting spine.  [indices] and
   [informative] are empty when the occurrence exposes no index telescope,
   which simply fords nothing. *)
let prepare_case_branch vars indname params params_num constrs branches
    indices informative cname =
  let (n, branch) = get_case_branch cname constrs branches in
  let (patterns, args0) =
    Coq_erasure.constructor_index_data params params_num cname
  in
  if List.length args0 <> n then
    internal_error
      ("constructor telescope arity mismatch for " ^ cname ^ " in " ^
       indname ^ ": branch binds " ^ string_of_int n ^
       " but normalized constructor has " ^ string_of_int (List.length args0))
  else
    let args = refresh_case_args vars args0 in
    let patterns = refresh_case_terms args0 args patterns in
    (* Fording solves a constructor argument whose result-index pattern is
       that argument itself.  Such a branch is reachable only at the
       scrutinee's own index, so the argument is instantiated with that
       index instead of being quantified: a binder left universal while
       occurring only on the right-hand side of the branch equation is
       outright inconsistent once the constructor collapses to its
       carrier.  Which positions those are is decided by
       [Coq_erasure.ford_indices], the same rule the classification applies
       to build a family's guard-side index metadata: the two must agree, or
       a guard would state index equations these branch equations do not
       match. *)
    let fording = Coq_erasure.ford_indices informative indices args patterns in
    let solved =
      List.map
        (fun s -> (s.Coq_erasure.ford_arg, s.Coq_erasure.ford_value))
        fording.Coq_erasure.ford_solved
    in
    let patterns = fording.Coq_erasure.ford_patterns in
    let subst_solved = subst_occurring solved in
    let spine =
      List.map
        (fun (name, _) ->
           match Hhlib.massoc name solved with
           | Some value -> value
           | None -> Var name)
        args
    in
    let args =
      List.fold_right
        (fun (name, ty) acc ->
           if List.mem_assoc name solved then acc else (name, subst_solved ty) :: acc)
        args []
    in
    (* The occurrence indices now reach the emitted equation itself, not
       just an index premise: they are substituted into the spine, and from
       there into the constructor pattern, the branch body and the types
       the scrutinee substitution rewrites.  Only [vars] and the retained
       [args] are ever quantified, so an index or pattern escaping them
       would be emitted as a free TPTP variable -- the prover rejects the
       whole problem and the goal is lost with no diagnostic.  Check the
       scope before anything is built from it. *)
    let bound_names = List.map fst (vars @ args) in
    if not (List.for_all (term_fvars_subset bound_names)
              (indices @ spine @ patterns))
    then
      internal_error "case index arguments escape the normalized scope"
    else
    let body = simpl (mk_long_app branch spine) in
    let body = subst_proof_args (List.rev vars) args body in
    (args, patterns, mk_long_app (Const(cname)) (params @ spine), body)

(* Refinement occurrence collapse: matching a subset value exposes the
   erased carrier itself, and the remaining proof payload binders are erased.
   [Coq_erasure.validate_subset] only classifies a constructor as [CSubset]
   when every non-carrier field is a proposition that stays propositional
   once the carrier binder is replaced by the (opaque) subset value -- in
   particular the carrier never heads a proof-payload type.  So the
   [check_prop] below cannot fail on a well-classified subset, and the
   informative-payload internal error is an unreachable consistency check. *)
let collapse_subset_case ~matched_term ~vars ~constrs ~branches subset_args carrier_idx =
  match constrs, branches with
  | [_], [(n, branch)] ->
     let args = subset_args in
     if List.length args <> n then
       internal_error "subset constructor telescope arity mismatch"
     else
       let args = refresh_case_args vars args in
       let body = simpl (mk_long_app branch (mk_vars args)) in
       subst_telescope_args (List.rev vars) args body
         (fun ctx idx arg_ty ->
            if idx = carrier_idx then
              Some matched_term
            else if Coq_typing.check_prop ctx arg_ty then
              Some (mk_proof_cast arg_ty)
            else
              internal_error "subset constructor has an unexpected informative payload")
  | _ -> internal_error "subset case is not a singleton constructor case"

let is_acc_ind indname = Coq_stdnames.is_init_wf "Acc" indname

let case_index_formals indty params params_num =
  Coq_erasure.index_formals_of
    (Coq_typing.get_type_args indty) params params_num

let constructor_index_condition index_formals informative actual_indices patterns =
  (* The two arities are derived differently -- the formals by evaluating
     the inductive's arity, the actual indices by the syntactic telescope
     length of the occurrence -- so report a mismatch between them here,
     where it names both sources, rather than let it reach the alignment
     report below as an unexplained surplus of formal arguments. *)
  if List.length index_formals <> List.length actual_indices then
    internal_error
      ("case predicate indices do not match the declared index telescope (" ^
       string_of_int (List.length actual_indices) ^ " actual, " ^
       string_of_int (List.length index_formals) ^ " declared)");
  let rec conjs actuals patterns informative acc =
    match actuals, patterns, informative with
    | actual :: actuals2, pattern :: patterns2, keep :: informative2 ->
       let acc =
         (* A forded position was already instantiated with the occurrence
            index, so its equality is a tautology. *)
         if keep && actual <> pattern then
           mk_eq actual pattern :: acc
         else
           acc
       in
       conjs actuals2 patterns2 informative2 acc
    | [], [], [] ->
       begin match acc with
       | [] -> None
       | _ -> Some (join_right mk_and acc)
       end
    | _ ->
       internal_error
         ("constructor result indices do not align with the case predicate (" ^
          string_of_int (List.length actuals) ^ " actual, " ^
          string_of_int (List.length patterns) ^ " constructor, " ^
          string_of_int (List.length informative) ^ " formal arguments remain)")
  in
  conjs actual_indices patterns informative []

let rec infer_term_type ctx = function
  | Var name ->
     begin try Some (List.assoc name ctx) with Not_found -> None end
  | Const name ->
     begin
       try Some (coqdef_type (Defhash.find name)) with Failure _ -> None
     end
  | App(fn, arg) ->
     begin match infer_term_type ctx fn with
     | Some fn_ty ->
        begin
          try
            match simpl fn_ty with
            | Prod(name, _, body) -> Some (simpl (substvar name arg body))
            | _ -> None
          with e when Hammer_errors.recoverable e -> None
        end
     | None -> None
     end
  | Lam(name, ty, body) ->
     begin match infer_term_type ((name, ty) :: ctx) body with
     | Some body_ty -> Some (Prod(name, ty, body_ty))
     | None -> None
     end
  | Case(indname, matched, _, raw_return_type, params_num, _) ->
     begin match infer_term_type ctx matched with
     | Some matched_ty ->
        begin match Coq_erasure.occurrence_indices indname matched_ty with
        | Some indices ->
           Some (simpl (mk_long_app raw_return_type (indices @ [matched])))
        | None -> None
        end
     | None -> None
     end
  | Cast(_, ty) -> Some ty
  | Fix(_, k, _, _, types, _) ->
     List.nth_opt types k
  | Let(value, (name, ty, body)) ->
     begin match infer_term_type ((name, ty) :: ctx) body with
     | Some body_ty -> Some (simpl (substvar name value body_ty))
     | None -> None
     end
  | _ -> None

(******************************************************************************)
(* Simplification of bodies of well-founded recursion *)

let program_wf_simpl tm =
  (* projector, packing constructor, index of the packed field it selects *)
  let proj_table =
    [ "projT1", "existT", 2;
      "projT2", "existT", 3;
      "proj1_sig", "exist", 2;
      "proj2_sig", "exist", 3 ]
  in
  let rebuild_app head args =
    match args with
    | [] -> head
    | _ -> mk_long_app head args
  in
  let rec simpl_rec tm =
    let tm =
      match tm with
      | App(x, y) -> App(simpl_rec x, simpl_rec y)
      | Lam(vname, vtype, body) -> Lam(vname, simpl_rec vtype, simpl_rec body)
      | Prod(vname, vtype, body) -> Prod(vname, simpl_rec vtype, simpl_rec body)
      | Quant(op, (vname, vtype, body)) -> Quant(op, (vname, simpl_rec vtype, simpl_rec body))
      | Let(value, (vname, _, body)) -> simpl_rec (substvar vname (simpl_rec value) body)
      | Case(indname, matched_term, return_type, raw_return_type, params_num, branches) ->
         Case(indname, simpl_rec matched_term, simpl_rec return_type,
              simpl_rec raw_return_type, params_num,
              List.map (fun (n, branch) -> (n, simpl_rec branch)) branches)
      | Cast(body, ty) -> Cast(simpl_rec body, simpl_rec ty)
      | Fix(cft, k, recargs, names, types, bodies) ->
         Fix(cft, k, recargs, names, List.map simpl_rec types, List.map simpl_rec bodies)
      | _ -> tm
    in
    match tm with
    | App(Lam(vname, _, body), x) -> simpl_rec (substvar vname x body)
    | _ ->
       begin
         match flatten_app tm with
         | Const pname, [_; _; packed] ->
            begin
              try
                let (_, ctor, idx) =
                  List.find
                    (fun (p, _, _) -> Coq_stdnames.is_init_specif p pname)
                    proj_table
                in
                begin match flatten_app packed with
                | Const cname, cargs
                    when Coq_stdnames.is_init_specif ctor cname && List.length cargs = 4 ->
                   simpl_rec (List.nth cargs idx)
                | _ -> tm
                end
              with Not_found ->
                tm
            end
         | head, args -> rebuild_app head args
       end
  in
  simpl_rec tm

let clear_declarations () =
  Hashtbl.clear constructor_formals_hash
