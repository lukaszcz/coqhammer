open Names
open Context
open EConstr

module Decl = Named.Declaration

let evar_hyps env sigma hyps =
  List.fold_right
    begin fun decl ids ->
      if Decl.exists (Termops.occur_existential sigma) decl ||
         (not (Id.Set.is_empty ids) &&
          not (Id.Set.disjoint ids (Termops.global_vars_set_of_decl env sigma decl)))
      then
        Id.Set.add (Decl.get_id decl) ids
      else
        ids
    end
    hyps Id.Set.empty

(* Adds the existential variables in [t] and in their types, and the variables
   in both, except the values given to the context of an existential variable. *)
let rec mentions sigma t (evars, ids) =
  match kind sigma t with
  | Constr.Var id -> (evars, Id.Set.add id ids)
  | Constr.Evar (evk, _) when Evar.Set.mem evk evars -> (evars, ids)
  | Constr.Evar (evk, _) ->
     mentions sigma (Evd.evar_concl (Evd.find_undefined sigma evk)) (Evar.Set.add evk evars, ids)
  | _ -> fold sigma (fun acc t -> mentions sigma t acc) (evars, ids) t

let linked_hyps env sigma hyps concl =
  let evar_ids = evar_hyps env sigma hyps in
  let rec grow ((evars, ids) as mentioned) linked rest =
    let is_linked decl =
      let (evars', ids') =
        Decl.fold_constr (mentions sigma) decl (Evar.Set.empty, Id.Set.empty)
      in
      Id.Set.mem (Decl.get_id decl) ids ||
      not (Evar.Set.disjoint evars evars') || not (Id.Set.disjoint linked ids')
    in
    match List.partition is_linked rest with
    | [], _ -> linked
    | decls, rest ->
       grow (List.fold_right (Decl.fold_constr (mentions sigma)) decls mentioned)
         (List.fold_right (fun decl -> Id.Set.add (Decl.get_id decl)) decls linked) rest
  in
  if Id.Set.is_empty evar_ids then
    evar_ids
  else
    grow (mentions sigma concl (Evar.Set.empty, Id.Set.empty)) Id.Set.empty
      (List.filter (fun decl -> Id.Set.mem (Decl.get_id decl) evar_ids) hyps)

(* Backward dependency closure: extends [ids] with the variables of the types
   and bodies in [env], as [vars] gives them, of those in it. *)
let rec close_deps vars env ids =
  let add id ids =
    match lookup_named id env with
    | decl -> Decl.fold_constr (fun t -> Id.Set.union (vars t)) decl ids
    | exception Not_found -> ids
  in
  let ids' = Id.Set.fold add ids ids in
  if Id.Set.equal ids ids' then ids else close_deps vars env ids'

(* Whether [ty] is a proposition *)
let is_prop env sigma ty =
  let open UnivGen.QualityOrSet in
  let quality = Retyping.get_sort_quality_of env sigma ty in
  is_prop quality || is_sprop quality

(* The variables that clearing must leave for [t]: those in it, where an
   existential variable that is not a proof has only the variables of its
   context that are not proofs, with what these and its type need. *)
let rec needed_vars env sigma t =
  let rec add ids t =
    match kind sigma t with
    | Constr.Evar ((evk, _) as ev) ->
       let evi = Evd.find_undefined sigma evk in
       let ctx = Evd.evar_filtered_context evi in
       let env' = Evd.evar_filtered_env env evi in
       let concl = Evd.evar_concl evi in
       let is_proof = is_prop env' sigma concl in
       let needed =
         List.fold_left
           (fun ids decl ->
              if is_proof || not (is_prop env' sigma (Decl.get_type decl)) then
                Id.Set.add (Decl.get_id decl) ids
              else ids)
           (needed_vars env' sigma concl) ctx
       in
       let needed = close_deps (Termops.global_vars_set env' sigma) env' needed in
       List.fold_left2
         (fun ids decl value ->
            if Id.Set.mem (Decl.get_id decl) needed then add ids value else ids)
         ids ctx (Evd.expand_existential sigma ev)
    | Constr.(Var _ | Const _ | Ind _ | Construct _) ->
       Id.Set.union (Termops.global_vars_set env sigma t) ids
    | _ -> fold sigma add ids t
  in
  add Id.Set.empty t

let needed_hyps env sigma ids goals =
  let vars = needed_vars env sigma in
  close_deps vars env (List.fold_left (fun ids goal -> Id.Set.union ids (vars goal)) ids goals)

let lib_const name = mkRef (Rocqlib.lib_ref name, EInstance.empty)

(* The quantifiers before a goal, the innermost first *)
type quantifier =
  | All of named_declaration
  | Ex of named_declaration

let declaration = function All decl | Ex decl -> decl

let map_declaration f = function
  | All decl -> All (f decl)
  | Ex decl -> Ex (f decl)

(* [body] for all values of [decl], or for its value if it is a definition *)
let close_decl sigma decl body =
  match decl with
  | Decl.LocalDef (x, value, _) -> Vars.replace_vars sigma [(x.binder_name, value)] body
  | Decl.LocalAssum _ -> mkNamedProd_or_LetIn sigma decl body

(* The existential variables of a goal and the variables in their contexts *)
let evars_and_contexts sigma hyps concl =
  let (evars, _) =
    List.fold_right (Decl.fold_constr (mentions sigma)) hyps
      (mentions sigma concl (Evar.Set.empty, Id.Set.empty))
  in
  let add_context evk ids =
    List.fold_left (fun ids decl -> Id.Set.add (Decl.get_id decl) ids) ids
      (Evd.evar_filtered_context (Evd.find_undefined sigma evk))
  in
  (evars, Evar.Set.fold add_context evars Id.Set.empty)

type siblings = {
  statements : EConstr.t list;
  shared : Evar.Set.t;
  context : Id.Set.t;
}

let siblings env sigma goal hyps concl =
  let (evars, context) = evars_and_contexts sigma hyps concl in
  let env_ids = Termops.vars_of_env env in
  let close evi =
    let bound decl own =
      let id = Decl.get_id decl in
      let is_shared =
        Id.Set.mem id context && Id.Set.mem id env_ids &&
        Decl.equal (ERelevance.equal sigma) (eq_constr sigma) decl (lookup_named id env) &&
        not (List.exists
               (fun d -> Termops.occur_var_in_decl env sigma (Decl.get_id d) decl) own)
      in
      if is_shared then own else decl :: own
    in
    List.fold_left (fun body decl -> close_decl sigma decl body) (Evd.evar_concl evi)
      (List.fold_right bound (Evd.evar_filtered_context evi) [])
  in
  let add evk evi goals =
    if Evar.equal evk goal || Evar.Set.mem evk evars ||
       Evar.Set.mem evk (Evd.given_up sigma) ||
       not (is_prop (Evd.evar_filtered_env env evi) sigma (Evd.evar_concl evi))
    then goals
    else
      let statement = close evi in
      (statement, Evarutil.undefined_evars_of_term sigma statement) :: goals
  in
  let add_evars = List.fold_left (fun evs (_, evs') -> Evar.Set.union evs evs') in
  let rec grow linked siblings rest =
    match List.partition (fun (_, evs) -> not (Evar.Set.disjoint linked evs)) rest with
    | [], _ -> siblings
    | near, rest -> grow (add_evars linked near) (siblings @ near) rest
  in
  let siblings =
    if Evar.Set.is_empty evars then [] else grow evars [] (Evd.fold_undefined add sigma [])
  in
  let mentioned = add_evars Evar.Set.empty siblings in
  { statements = List.map fst siblings; shared = Evar.Set.inter evars mentioned; context }

(* The undefined existential variables in the value of [evk] *)
let open_evars sigma evk =
  let EvarInfo evi = Evd.find sigma evk in
  Evarutil.undefined_evars_of_term sigma (mkEvar (evk, Evd.evar_identity_subst evi))

let is_set solved evk = Evarutil.advance solved evk = None

let sets_evar sigma solved goal =
  Evd.fold_undefined
    (fun evk _ found -> found || (not (Evar.equal evk goal) && is_set solved evk))
    sigma false

let sets_shared sigma solved siblings =
  Evar.Set.exists (fun evk -> Evar.Set.exists (is_set solved) (open_evars sigma evk))
    siblings.shared

(* A value of each [Ex] whose type does not depend on another one is assumed. *)
let close env sigma quantifiers concl =
  let ex = lib_const "core.ex.type" in
  let rec go dependent = function
    | [] -> concl
    | quantifier :: rest ->
       let decl = declaration quantifier in
       let id = Decl.get_id decl in
       let depends =
         not (Id.Set.disjoint dependent (Termops.global_vars_set_of_decl env sigma decl))
       in
       match quantifier with
       | All decl ->
          let body = go (if depends then Id.Set.add id dependent else dependent) rest in
          close_decl sigma decl body
       | Ex decl ->
          let ty = Decl.get_type decl in
          let body = mkNamedLambda_or_LetIn sigma decl (go (Id.Set.add id dependent) rest) in
          let exists = mkApp (ex, [| ty; body |]) in
          if depends then exists
          else mkArrow ty (Decl.get_relevance decl) exists
  in
  go Id.Set.empty (List.rev quantifiers)

(* The products at the head of [concl] as declarations, the innermost first,
   with names that are not in [avoid], and the rest. *)
let intro_products sigma avoid concl =
  let (ctx, body) = decompose_prod_decls sigma concl in
  let (_, subst, decls) =
    List.fold_right
      begin fun decl (avoid, subst, decls) ->
        let fresh = function
          | Name id -> Namegen.next_ident_away id avoid
          | Anonymous -> Namegen.next_ident_away (Id.of_string "x") avoid
        in
        let decl =
          Decl.of_rel_decl fresh (Rel.Declaration.map_constr (Vars.substl subst) decl)
        in
        let id = Decl.get_id decl in
        (Id.Set.add id avoid, mkVar id :: subst, decl :: decls)
      end
      ctx (avoid, [], [])
  in
  (decls, Vars.substl subst body)

(* The existential variables of [concl] and of the types and contexts of these,
   each before those that its own type or context mentions. *)
let ordered_evars sigma concl =
  let rec visit evk (seen, order) =
    if Evar.Set.mem evk seen then
      (seen, order)
    else
      let mentioned =
        Evarutil.filtered_undefined_evars_of_evar_info sigma (Evd.find_undefined sigma evk)
      in
      let (seen, order) = Evar.Set.fold visit mentioned (Evar.Set.add evk seen, order) in
      (seen, evk :: order)
  in
  snd (Evar.Set.fold visit (Evarutil.undefined_evars_of_term sigma concl) (Evar.Set.empty, []))

(* The values of the context of [evk] at each of its occurrences in [t] *)
let rec occurrences sigma evk t acc =
  let acc = fold sigma (fun acc t -> occurrences sigma evk t acc) acc t in
  match kind sigma t with
  | Constr.Evar ((evk', _) as ev) when Evar.equal evk evk' ->
     Evd.expand_existential sigma ev :: acc
  | _ -> acc

(* [t] with [f values] for each occurrence of [evk] *)
let rec replace sigma evk f t =
  match kind sigma t with
  | Constr.Evar ((evk', _) as ev) when Evar.equal evk evk' ->
     f (List.map (replace sigma evk f) (Evd.expand_existential sigma ev))
  | _ -> map sigma (replace sigma evk f) t

(* The variables that a new quantifier must not have the name of *)
let bound_vars env quantifiers =
  List.fold_left (fun ids q -> Id.Set.add (Decl.get_id (declaration q)) ids)
    (Termops.vars_of_env env) quantifiers

(* Adds [quantifier] just inside the variables in [scope]. *)
let rec insert quantifier scope = function
  | q :: qs when not (Id.Set.mem (Decl.get_id (declaration q)) scope) ->
     q :: insert quantifier scope qs
  | qs -> quantifier :: qs

(* Quantifies [evk] in [concl] under [quantifiers]. *)
let quantify_evar env sigma (quantifiers, concl) evk =
  let occs =
    List.fold_right
      (fun q -> Decl.fold_constr (occurrences sigma evk) (declaration q))
      quantifiers (occurrences sigma evk concl [])
  in
  if occs = [] then
    (quantifiers, concl)
  else
    let evi = Evd.find_undefined sigma evk in
    let ctx = Evd.evar_filtered_context evi in
    let avoid = bound_vars env quantifiers in
    let fresh id params =
      Namegen.next_ident_away id
        (List.fold_left (fun ids (_, d) -> Id.Set.add (Decl.get_id d) ids) avoid params)
    in
    let mentions_param params t =
      let ids = Termops.global_vars_set env sigma t in
      List.exists (fun (_, d) -> Id.Set.mem (Decl.get_id d) ids) params
    in
    (* The common value of each variable of the context, or a new parameter where
       the values differ, are not closed, or have a type with a parameter; and the
       parameters with the variables that they stand for *)
    let instantiate decl values (subst, params) =
      let decl = Decl.map_constr (Vars.replace_vars sigma subst) decl in
      let id = Decl.get_id decl and value = List.hd values in
      if Vars.closed0 sigma value && List.for_all (eq_constr sigma value) values &&
         not (Decl.exists (mentions_param params) decl)
      then
        ((id, value) :: subst, params)
      else
        match decl with
        | Decl.LocalDef (_, body, _) -> ((id, body) :: subst, params)
        | Decl.LocalAssum _ ->
           let id' = fresh id params in
           ((id, mkVar id') :: subst, (id, Decl.set_id id' decl) :: params)
    in
    let values =
      List.fold_right (List.map2 List.cons) occs (List.map (fun _ -> []) ctx)
    in
    let (subst, params) = List.fold_right2 instantiate ctx values ([], []) in
    let over_params body =
      List.fold_left (fun body (_, d) -> mkNamedProd_or_LetIn sigma d body) body params
    in
    let value_ty = Vars.replace_vars sigma subst (Evd.evar_concl evi) in
    let ty = over_params value_ty in
    let name = fresh (Termops.evar_suggested_name env sigma evk) params in
    let quantifier = Ex (Decl.LocalAssum (make_annot name (Evd.evar_relevance evi), ty)) in
    let scope =
      List.fold_left
        (fun ids (_, value) -> Id.Set.union (Termops.global_vars_set env sigma value) ids)
        Id.Set.empty subst
    in
    let apply values =
      let args =
        List.filter (fun (d, _) -> List.mem_assoc (Decl.get_id d) params)
          (List.combine ctx values)
      in
      applist (mkVar name, List.rev_map snd args)
    in
    let replace = replace sigma evk apply in
    let quantifiers =
      insert quantifier scope
        (List.map (map_declaration (Decl.map_constr replace)) quantifiers)
    in
    let quantifiers =
      if params = [] || mentions_param params value_ty || isSort sigma value_ty ||
         is_prop (Evd.evar_filtered_env env evi) sigma (Evd.evar_concl evi)
      then quantifiers
      else
        (* the provers cannot make a constant function *)
        let binder id = make_annot id ERelevance.relevant in
        let c = fresh (Id.of_string "c") params in
        let args = List.rev_map (fun (_, d) -> mkVar (Decl.get_id d)) params in
        let is_constant =
          over_params
            (mkApp (lib_const "core.eq.type",
                    [| value_ty; applist (mkVar name, args); mkVar c |]))
        in
        let premise =
          mkNamedProd sigma (binder c) value_ty
            (mkApp (lib_const "core.ex.type",
                    [| ty; mkNamedLambda sigma (binder name) ty is_constant |]))
        in
        let id = Namegen.next_ident_away (Id.of_string "constants") (Id.Set.add name avoid) in
        insert (All (Decl.LocalAssum (binder id, premise))) scope quantifiers
    in
    (quantifiers, replace concl)

let quantify env sigma hyps siblings concl =
  let nf_beta = Reductionops.nf_beta env sigma in
  let hyps = List.map (Decl.map_constr nf_beta) hyps
  and siblings = List.map nf_beta siblings and concl = nf_beta concl in
  let evars =
    ordered_evars sigma
      (List.fold_right (fun ty concl -> mkArrow ty ERelevance.relevant concl) siblings
         (it_mkNamedProd_or_LetIn sigma concl hyps))
  in
  let (products, concl) = intro_products sigma (Termops.vars_of_env env) concl in
  (* [exists _ : S, G] is [S /\ G]. *)
  let add_sibling quantifiers ty =
    let name = Namegen.next_ident_away (Id.of_string "s") (bound_vars env quantifiers) in
    insert (Ex (Decl.LocalAssum (make_annot name ERelevance.relevant, ty)))
      (Termops.global_vars_set env sigma ty) quantifiers
  in
  let (quantifiers, concl) =
    List.fold_left (quantify_evar env sigma)
      (List.fold_left add_sibling
         (List.map (fun decl -> All decl) (products @ hyps)) siblings,
       concl)
      evars
  in
  close env sigma quantifiers concl

let joint_goal env sigma cleared siblings concl =
  let context =
    List.filter (fun decl -> not (List.mem (Decl.get_id decl) cleared))
      (named_context env)
  in
  let (shared, own) =
    List.partition (fun decl -> Id.Set.mem (Decl.get_id decl) siblings.context) context
  in
  let conj = lib_const "core.and.type" in
  let goal =
    List.fold_right (fun ty goal -> mkApp (conj, [| ty; goal |])) siblings.statements
      (it_mkNamedProd_or_LetIn sigma concl own)
  in
  let env = Environ.reset_with_named_context (val_of_named_context shared) env in
  let (sigma, goal) = Evarutil.new_evar env sigma (Reductionops.nf_beta env sigma goal) in
  (sigma, fst (destEvar sigma goal))

(* The conclusion and the parts of the hypotheses, with how a tactic names them *)
let places hyps concl =
  let hyp_places decl places =
    let place part =
      Pp.(str (" in (" ^ part ^ " of ") ++ Id.print (Decl.get_id decl) ++ str ")")
    in
    (place "type", Decl.get_type decl) ::
      Option.fold_right (fun value places -> (place "value", value) :: places)
        (Decl.get_value decl) places
  in
  (Pp.mt (), concl) :: List.fold_right hyp_places hyps []

(* The tactic that gives [evk] the printed value, if one of [places] has it *)
let instantiate_command sigma places evk value =
  let rec evars acc t =
    match kind sigma t with
    | Constr.Evar (evk, _) -> evk :: acc
    | _ -> fold sigma evars acc t
  in
  let command (place, t) =
    Option.map
      (fun n ->
         Pp.(string_of_ppcmds
               (str "instantiate (" ++ int n ++ str " := " ++ value ++ str ")" ++ place)))
      (CList.index_opt Evar.equal evk (evars [] t))
  in
  List.find_map command places

let instantiate env sigma solved hyps concl =
  let places = places hyps concl in
  let is_known evk' = Evd.mem sigma evk' && Evd.evar_has_name evk' sigma in
  let set evk (sigma, commands) =
    let evi = Evd.find_undefined sigma evk in
    let value = Evarutil.nf_evar solved (mkEvar (evk, Evd.evar_identity_subst evi)) in
    let evars = Evarutil.undefined_evars_of_term solved value in
    if Evar.Set.mem evk evars || not (Evar.Set.for_all is_known evars) then
      (sigma, commands)
    else
      let printed = Printer.pr_leconstr_env (Evd.evar_filtered_env env evi) solved value in
      match instantiate_command sigma places evk printed with
      | Some command -> (Evd.define evk value sigma, command :: commands)
      | None -> (sigma, commands)
  in
  (* The type of an existential variable is set first: the tactic would set it
     too, and the positions of the others would change. *)
  let (sigma, commands) =
    List.fold_right set (ordered_evars sigma (it_mkNamedProd_or_LetIn sigma concl hyps))
      (Evd.set_universe_context sigma (Evd.ustate solved), [])
  in
  (sigma, List.rev commands)

let expand_applied_evars env sigma hyps concl =
  let places = places hyps concl in
  let is_predicate sigma evk =
    let evi = Evd.find_undefined sigma evk in
    Reductionops.is_arity (Evd.evar_env env evi) sigma (Evd.evar_concl evi)
  in
  let rec expand ((sigma, commands) as acc) t =
    match kind sigma t with
    | Constr.App (h, args) when isEvar sigma h &&
                                Array.for_all (fun a -> isRel sigma a || isVar sigma a) args &&
                                not (is_predicate sigma (fst (destEvar sigma h))) ->
       let (sigma', _) =
         Evardefine.evar_absorb_arguments env sigma (destEvar sigma h) (Array.to_list args)
       in
       let (binders, _) = decompose_lambda sigma' h in
       let value =
         Pp.(str "fun" ++
               prlist (fun (x, _) -> str " " ++ Name.print x.binder_name) (List.rev binders) ++
               str " => _")
       in
       (sigma', Option.List.cons
                  (instantiate_command sigma places (fst (destEvar sigma h)) value) commands)
    | _ -> fold sigma expand acc t
  in
  let (sigma, commands) = List.fold_left (fun acc (_, t) -> expand acc t) (sigma, []) places in
  (sigma, List.rev commands)
