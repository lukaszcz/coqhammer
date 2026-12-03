open Hammer_lib
open Hammer_tactics
open Hammer_errors
open Sauto

open Util
open Names
open Sorts
open Constr
open Context
open Proofview.Notations

open Ltac_plugin

module Utils = Hhutils

(***************************************************************************************)
type hammer_mode =
  | Prediction
  | Choice of EConstr.t list

let mk_id x = Hh_term.Id x
let mk_app x y = Hh_term.Comb(x, y)
let mk_comb (x, y) = mk_app x y

let tuple (l : Hh_term.hhterm list) =
  match l with
  | [] -> failwith "tuple: empty list"
  | [h] -> h
  | h :: t ->
    List.fold_left mk_app h t

let global_name glob =
  Libnames.string_of_path (Nametab.path_of_global (Globnames.canonical_gr glob))

let hhterm_of_global glob = mk_id (global_name glob)

let hhterm_of_sort s = match s with
  (* SProp is intentionally collapsed to Prop: like Prop it is
     proof-irrelevant, so in the FOL translation its inhabitants become the
     opaque $Proof constant and its types become formulas, exactly as for Prop.
     See issue #141. *)
  | SProp -> mk_id "$Prop"
  | Prop -> mk_id "$Prop"
  | Set  -> mk_id "$Set"
  | Type _ -> mk_id "$Type"
  | QSort _ -> mk_id "$Type"

let hhterm_of_constant c =
  tuple [mk_id "$Const"; hhterm_of_global (Names.GlobRef.ConstRef c)]

let hhterm_of_inductive i =
  tuple [mk_id "$Ind"; hhterm_of_global (Names.GlobRef.IndRef i);
         mk_id (string_of_int (Inductiveops.inductive_nparams (Global.env()) i))]

let hhterm_of_construct cstr =
  tuple [mk_id "$Construct"; hhterm_of_inductive (fst cstr);
         hhterm_of_global (Names.GlobRef.ConstructRef cstr)]

let hhterm_of_var v =
  tuple [mk_id "$Var"; hhterm_of_global (Names.GlobRef.VarRef v)]

let hhterm_of_intarray a =
  tuple ((mk_id "$IntArray") :: (List.map mk_id (List.map string_of_int (Array.to_list a))))

let hhterm_of_caseinfo ci =
  let {ci_ind = ci_ind; ci_npar = ci_npar; ci_cstr_ndecls = ci_cstr_ndecls;
       ci_cstr_nargs = ci_cstr_nargs; ci_pp_info = ci_pp_info; } = ci
  in
  tuple [mk_id "$CaseInfo"; hhterm_of_inductive ci_ind;
         mk_id (string_of_int ci_npar);
         hhterm_of_intarray ci_cstr_ndecls;
         hhterm_of_intarray ci_cstr_nargs]

(* Unsafe *)
let hhterm_of_name name = match name.binder_name with
  | Name.Name id -> tuple [mk_id "$Name"; mk_id (Id.to_string id)]
  | Name.Anonymous  -> tuple [mk_id "$Name"; mk_id "$Anonymous"]

let hhterm_of_namearray a =
  tuple ((mk_id "$NameArray") :: (List.map hhterm_of_name (Array.to_list a)))

let hhterm_of_bool b =
  if b then mk_app (mk_id "$Bool") (mk_id "$True")
  else mk_app (mk_id "$Bool") (mk_id "$False")

let rec hhterm_of (t : Constr.t) : Hh_term.hhterm =
  match Constr.kind t with
  | Rel n -> tuple [mk_id "$Rel"; mk_id (string_of_int n)]
  | Meta n -> raise (HammerError "Metavariables not supported.")
  | Var v -> hhterm_of_var v
  | Sort s -> tuple [mk_id "$Sort"; hhterm_of_sort s]
  | Cast (ty1,ck,ty2) -> tuple [mk_id "$Cast"; hhterm_of ty1; hhterm_of ty2]
  | Prod (na,ty,c)    ->
     tuple [mk_id "$Prod"; hhterm_of_name na; hhterm_of ty; hhterm_of c]
  | Lambda (na,ty,c)  ->
     tuple [mk_id "$Lambda"; hhterm_of_name na; hhterm_of ty; hhterm_of c]
  | LetIn (na,b,ty,c) ->
     tuple [mk_id "$LetIn"; hhterm_of_name na; hhterm_of b; hhterm_of ty; hhterm_of c]
  | App (f,args)      ->
     tuple [mk_id "$App"; hhterm_of f; hhterm_of_constrarray args]
  | Const (c,u)       -> hhterm_of_constant c
  | Proj (p,_,c)        -> tuple [mk_id "$Proj";
                                hhterm_of_constant (Projection.constant p);
                                hhterm_of_bool (Projection.unfolded p);
                                hhterm_of c]
  | Evar (evk,cl)     -> raise (HammerError "Existential variables not supported.")
  | Ind (ind,u)       -> hhterm_of_inductive ind
  | Construct (ctr,u) -> hhterm_of_construct ctr
  | Case (ci,u,pms,p,iv,c,bl)  ->
    let (ci, (p,_), iv, c, bl) = Inductive.expand_case (Global.env ()) (ci, u, pms, p, iv, c, bl) in
      tuple ([mk_id "$Case"; hhterm_of_caseinfo ci ; hhterm_of p;
        hhterm_of c; hhterm_of_constrarray bl])
  | Fix (nvn,recdef) -> tuple [mk_id "$Fix";
                               hhterm_of_intarray (fst nvn);
                               mk_id (string_of_int (snd nvn));
                               hhterm_of_precdeclaration recdef]
  | CoFix (n,recdef) -> tuple [mk_id "$CoFix";
                               mk_id (string_of_int n);
                               hhterm_of_precdeclaration recdef]
  | Int n            -> tuple [mk_id "$Int";
                               mk_id (Uint63.to_string n)]
  | Float n          -> tuple [mk_id "$Float";
                               mk_id (Float64.to_string n)]
  | String _         -> raise (HammerError "Primitive strings not supported.")
  | Array _          -> raise (HammerError "Primitive arrays not supported.")

and hhterm_of_constrarray a =
  tuple ((mk_id "$ConstrArray") :: List.map hhterm_of (Array.to_list a))
and hhterm_of_precdeclaration (a,b,c) =
  tuple [(mk_id "$PrecDeclaration") ; hhterm_of_namearray a;
         hhterm_of_constrarray b; hhterm_of_constrarray c]

let get_type_of env evmap t =
  EConstr.to_constr evmap (Retyping.get_type_of env evmap (EConstr.of_constr t))

(* A primitive projection [c.(p)] has no representation the case translation
   understands: [Coq_convert] turns it into an [unsupported__] atom, which then
   stands as the scrutinee of the surrounding dependent match and makes the case
   scrutinee type escape its normalized scope.  Put every projection back in its
   compatibility form -- the projection constant applied to the record's
   parameters and value -- before encoding.  Retyping reads the parameters off
   the record value's type, so the value has to be typed in its own local
   context: thread the context through the binders and expand bottom up. *)
let expand_projections env sigma c =
  let rec aux env c =
    match EConstr.kind sigma c with
    | Constr.Proj (p, _, s) ->
       (* [expand_projection] reconstructs the record's inductive arguments from
          the type of [s]; those arguments may themselves contain projections,
          so re-traverse the whole compatibility application. *)
       aux env (Retyping.expand_projection env sigma p (aux env s) [])
    | _ ->
       Termops.map_constr_with_full_binders env sigma
         EConstr.push_rel aux env c
  in
  aux env c

let without_projections env evmap t =
  try EConstr.to_constr evmap (expand_projections env evmap (EConstr.of_constr t))
  with e when CErrors.noncritical e -> t

(* A primitive projection's own compatibility constant is defined by that very
   projection ([fun params r => r.(p)]), so expanding it would rewrite the
   constant to a reference to itself and loop.  Detect exactly that shape -- a
   run of lambdas ending in [p] applied to the last bound variable, with [p]'s
   compatibility constant being the very constant [c] we are defining.  Such a
   constant is treated as opaque (see [hhproof_of]): its body is the projection
   and carries no first-order content, and unfolding it into a match scrutinee
   position would only reintroduce the unsupported projection the expansion is
   meant to eliminate.  A body that merely happens to head with some other
   projection is still expanded, so projections nested deeper inside it are not
   left behind. *)
let rec strip_lambda t =
  match Constr.kind t with
  | Constr.Lambda (_, _, b) -> strip_lambda b
  | _ -> t

let is_self_projection env c b =
  match Constr.kind (strip_lambda b) with
  | Constr.Proj (p, _, _) -> Environ.QConstant.equal env (Projection.constant p) c
  | _ -> false

(* only for constants *)
let hhproof_of env sigma c =
  (* [body_of_constant] may raise [Not_found] when the opaque proof body
     is not accessible in the current process. This happens with parallel
     proof processing in an IDE (e.g. CoqIDE), where opaque proofs are
     delegated to worker processes and their opaque tables are not loaded
     here (issue #86). A constant whose body cannot be accessed is treated
     as an axiom. *)
  begin match Utils.body_of_constant c with
  | Some (b, _, _) ->
     if is_self_projection env c b then mk_id "$Axiom"
     else hhterm_of (without_projections env sigma b)
  | None -> mk_id "$Axiom"
  | exception Not_found -> mk_id "$Axiom"
  end

(* Whether one of the constructor field declarations [fields], given outermost
   first, is a field whose type depends on an earlier field, as the second
   field of [existT] does.  A let-in is not a field, but a field that uses a
   let-in whose body or type depends on an earlier field depends on that
   field. *)
let has_dependent_field fields =
  (* [marks]: one flag per earlier declaration, innermost first, telling
     whether it is a field or a let-in that depends on one. *)
  let rec check marks = function
    | [] -> false
    | decl :: rest ->
       let uses c =
         List.exists_i
           (fun i is_field -> is_field && not (Vars.noccurn i c)) 1 marks
       in
       let ty = Rel.Declaration.get_type decl in
       match Rel.Declaration.get_value decl with
       | None -> uses ty || check (true :: marks) rest
       | Some body -> check ((uses body || uses ty) :: marks) rest
  in
  check [] fields

(* Whether the constructor [j], counted from 0, of the inductive body [mip]
   has a field whose type depends on an earlier field ([has_dependent_field]),
   read from its type in normal form. *)
let ctor_has_dependent_field mip j =
  has_dependent_field
    (List.rev
       (List.firstn mip.Declarations.mind_consnrealdecls.(j)
          (fst mip.Declarations.mind_nf_lc.(j))))

(* The facts the kernel records of the declaration [glob_ref]
   ([Hh_term.kernel_facts]), under the names of [hhterm_of_global]. *)
let kernel_facts env glob_ref =
  match glob_ref with
  | Names.GlobRef.IndRef (mind, _) ->
     let mib = Environ.lookup_mind mind env in
     Hh_term.Inductive_facts
       { if_block =
           List.init (Array.length mib.Declarations.mind_packets)
             (fun k -> global_name (Names.GlobRef.IndRef (mind, k)));
         if_finite =
           mib.Declarations.mind_finite <> Declarations.CoFinite }
  | Names.GlobRef.ConstructRef (ind, j) ->
     let (_, mip) = Inductive.lookup_mind_specif env ind in
     Hh_term.Constructor_facts (ctor_has_dependent_field mip (j - 1))
  | Names.GlobRef.ConstRef _ | Names.GlobRef.VarRef _ -> Hh_term.No_facts

let hhdef_of_global env sigma glob_ref : (string * Hh_term.hhdef) =
  let glob_ref = Globnames.canonical_gr glob_ref in
  let ty = fst (Typeops.type_of_global_in_context env glob_ref) in
  let kind = get_type_of env sigma ty in
  let const = match glob_ref with
    | Names.GlobRef.ConstRef c -> hhterm_of_constant c
    | Names.GlobRef.IndRef i   -> hhterm_of_inductive i
    | Names.GlobRef.ConstructRef cstr -> hhterm_of_construct cstr
    | Names.GlobRef.VarRef v -> hhterm_of_var v
  in
  let filename_aux = match glob_ref with
    | Names.GlobRef.ConstRef c -> Constant.to_string c
    | Names.GlobRef.IndRef i   -> MutInd.to_string (fst i)
    | Names.GlobRef.ConstructRef cstr -> MutInd.to_string ((Hhlib.comp fst fst) cstr)
    | Names.GlobRef.VarRef v -> Id.to_string v
  in
  let term = match glob_ref with
    | Names.GlobRef.ConstRef c -> Hh_term.delay_hhterm (fun () -> hhproof_of env sigma c)
    | _ -> Hh_term.delay_hhterm (fun () -> mk_id "$Axiom")
  in
  let opaque = match glob_ref with
    | Names.GlobRef.ConstRef c -> Declareops.is_opaque (Global.lookup_constant c)
    | _ -> true
  in
  let filename =
     let l = Str.split (Str.regexp "\\.") filename_aux in
     Filename.dirname (String.concat "/" l)
  in
  (filename,
   (const, opaque, hhterm_of kind,
    Hh_term.delay_hhterm
      (fun () -> hhterm_of (without_projections env sigma ty)),
    term, lazy (kernel_facts env glob_ref)))

let hhdef_of_hyp env sigma (id, maybe_body, ty) =
  let kind = get_type_of env sigma ty in
  let body =
    match maybe_body with
    | Some b -> Hh_term.delay_hhterm (fun () -> hhterm_of (without_projections env sigma b))
    | None -> Hh_term.delay_hhterm (fun () -> mk_id "$Axiom")
  in
  let opaque =
    match maybe_body with
    | Some b -> false
    | None -> true
  in
  (mk_comb(mk_id "$Const", mk_id (Id.to_string id)), opaque, hhterm_of kind,
   Hh_term.delay_hhterm
     (fun () -> hhterm_of (without_projections env sigma ty)),
   body, lazy Hh_term.No_facts)

let get_hyps gl =
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  let make_good =
    function
    | Context.Named.Declaration.LocalAssum(x, y) ->
       (x.binder_name, None, EConstr.to_constr sigma y)
    | Context.Named.Declaration.LocalDef(x, y, z) ->
       (x.binder_name, Some (EConstr.to_constr sigma y), EConstr.to_constr sigma z)
  in
  List.map (Hhlib.comp (hhdef_of_hyp env sigma) make_good) (Proofview.Goal.hyps gl)

let get_goal gl =
  let env = Proofview.Goal.env gl and sigma = Proofview.Goal.sigma gl in
  (mk_comb(mk_id "$Const", mk_id Coq_transl.conjecture_name),
   true,
   mk_comb(mk_id "$Sort", mk_id "$Prop"),
   Hh_term.delay_hhterm (fun () ->
     hhterm_of (without_projections env sigma
                  (EConstr.to_constr sigma (Proofview.Goal.concl gl)))),
   Hh_term.delay_hhterm (fun () ->
     mk_comb(mk_id "$Const", mk_id Coq_transl.conjecture_name)),
   lazy Hh_term.No_facts)

let my_search env =
  let save_in_list refl glob_ref env sigma c = refl := glob_ref :: !refl in
  let ans = ref [] in
  let filter_modules glob_ref =
    Opt.FilterSet.for_all (fun m -> not (Utils.match_globref m glob_ref))
      (Opt.HammerFilterTable.v ())
  in
  let filter glob_ref kind env sigma typ =
    (if !Opt.search_blacklist then
       Search.blacklist_filter glob_ref kind env sigma typ
     else
       true)
    &&
    filter_modules glob_ref
  in
  let iter glob_ref kind env sigma typ =
    if filter glob_ref kind env sigma typ then save_in_list ans glob_ref env sigma typ
  in
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let () = Search.generic_search env sigma iter in
  List.filter
    begin fun glob_ref ->
      try
        ignore (Typeops.type_of_global_in_context env glob_ref);
        true
      with _ ->
        false
    end
    (List.rev !ans)

let unique_hhdefs hhdefs =
  let hash = Hashtbl.create 128 in
  List.filter
    begin fun (_, def) ->
      let name = Hh_term.get_hhdef_name def in
      if Hashtbl.mem hash name then
        false
      else
        begin
          Hashtbl.add hash name true;
          true
        end
    end
    hhdefs

let get_defs env sigma : Hh_term.hhdef list =
  List.map snd (unique_hhdefs
                  (List.map (hhdef_of_global env sigma) (my_search env)))

(* The three views of a goal every entry point below starts from.  Building the
   selection context from them is left to the caller: it reads the filtering
   options, so some entry points must set those first. *)
let get_goal_context env sigma gl =
  (get_goal gl, get_hyps gl, get_defs env sigma)

(* The selection context for every path that goes on to extract features.
   [Features.prepare_def_slots] must run before [Features.extract]: extraction
   releases the converted trees that ranking the definitional candidates
   reads, so preparing the slots afterwards would convert every candidate
   whose size is not cached yet a second time.  Paths that never extract (such
   as [hammer_features_tac]) build the context directly and leave the ranking
   unforced. *)
let make_extraction_ctx hyps defs goal =
  let ctx = Features.make_selection_ctx hyps defs goal in
  Features.prepare_def_slots ctx;
  ctx

let get_given_lemmas env sigma l : Hh_term.hhdef list =
  let get_lemma c =
    let r =
      try fst (EConstr.destRef sigma c)
      with Constr.DestKO ->
        raise (HammerError ("Lemma " ^ Utils.constr_to_string sigma c ^
                              " not found in the environment."))
    in
    try hhdef_of_global env sigma r
    with e when CErrors.noncritical e ->
      raise (HammerError ("Lemma " ^ Utils.constr_to_string sigma c ^
                            " cannot be used: " ^ Pp.string_of_ppcmds (CErrors.print e)))
  in
  List.map snd (unique_hhdefs (List.map get_lemma l))

let ltac_timeout tm tac (args: Tacinterp.Value.t list) =
  Timeout.ptimeout tm (Utils.ltac_eval tac args)

let globref_to_econstr r =
  match r with
  | Names.GlobRef.VarRef(v) -> EConstr.mkVar v
  | Names.GlobRef.ConstRef(c) -> EConstr.UnsafeMonomorphic.mkConst c
  | Names.GlobRef.IndRef(i) -> EConstr.UnsafeMonomorphic.mkInd i
  | Names.GlobRef.ConstructRef(cr) -> EConstr.UnsafeMonomorphic.mkConstruct cr

let globref_to_const r =
  match r with
  | Names.GlobRef.ConstRef(c) -> c
  | _ -> failwith "globref: not a constant"

let mk_lst_str pref lst =
  let get_name x =
    Hhlib.drop_prefix x "Top."
  in
  match lst with
  | [] -> ""
  | h :: t -> pref ^ " " ^ List.fold_right (fun x a -> get_name x ^ ", " ^ a) t (get_name h)

(* Whether [s] names a hypothesis of the goal.  Decided against the named
   context of [env], not through Nametab, where a global of the same short
   name would shadow the hypothesis. *)
let is_hyp_name env s =
  Id.is_valid s &&
  match Environ.lookup_named (Id.of_string s) env with
  | _ -> true
  | exception Not_found -> false

(* The names of an ATP core are resolved by [locate_globals] and
   [locate_inductives].  A name that does not resolve where it must was
   decoded wrongly, or translated so, and dropping it would hide the
   breakage, so it is a [HammerError] naming the premise.  [get_tac_args]
   resolves the names before any tactic runs, so the error is not taken for
   a failed reconstruction. *)

let premise_not_found s =
  HammerError ("ATP premise " ^ s ^ " not found in the environment.")

(* The global the name [s] of an ATP core resolves to, if any.  A name that
   is not a well-formed qualified identifier, such as one containing '$',
   resolves to none, like one that names no global. *)
let locate_premise s =
  match Libnames.qualid_of_string s with
  | exception CErrors.UserError _ -> None
  | qid ->
     match Nametab.locate qid with
     | r -> Some r
     | exception Not_found -> None

(* The globals the dependencies or definitions [names] of an ATP core, none
   of them a hypothesis of the goal, resolve to.  A valid identifier that
   names no global is a local the goal no longer has, and a name resolving
   to a section variable is one that is not a hypothesis of the goal; both
   contribute nothing and are dropped.  Any other name must resolve. *)
let locate_globals names =
  List.filter_map
    begin fun s ->
      match locate_premise s with
      | Some (Names.GlobRef.VarRef(_)) -> None
      | Some r -> Some r
      | None ->
         if Id.is_valid s then None
         else raise (premise_not_found s)
    end
    names

(* The inductive types the inversion or case subjects [names] of an ATP core
   resolve to: every name must resolve to one. *)
let locate_inductives names =
  List.map
    begin fun s ->
      match locate_premise s with
      | Some (Names.GlobRef.IndRef(i)) -> i
      | Some _ ->
         raise (HammerError ("ATP premise " ^ s ^ " is not an inductive type."))
      | None -> raise (premise_not_found s)
    end
    names

(* The inversion hints [hints] of the core [info] with the families of the
   mutual block of each family of a local fact of [info]
   (Atp_names.inversion_hints), read from the kernel ([kernel_facts]) as
   the names of the core resolve; a name that resolves to no inductive
   adds none, and [locate_inductives] reports it.  Reconstruction is given
   these hints ([get_tac_args]) and the report of the core shows them
   ([report_success]). *)
let block_hints env info hints =
  let block s =
    match locate_premise s with
    | Some (Names.GlobRef.IndRef _ as r) ->
       begin match kernel_facts env r with
       | Hh_term.Inductive_facts { if_block; _ } -> if_block
       | Hh_term.Constructor_facts _ | Hh_term.No_facts -> []
       end
    | _ -> []
  in
  Atp_names.inversion_hints ~block info.Provers.hinvs hints

let get_tac_args env info =
  let is_hyp = is_hyp_name env in
  (* A name that is a hypothesis is local only, whatever OwnerRetention says:
     it is neither resolved as a global dependency nor unfolded as a
     definition.  A local definition the core unfolds but does not list as a
     dependency is therefore kept through the owners, so only with
     OwnerRetention on. *)
  let (local_deps, deps) = List.partition is_hyp info.Provers.deps in
  let defs = List.filter (fun s -> not (is_hyp s)) info.Provers.defs in
  let owners =
    if !Opt.owner_retention then List.filter is_hyp info.Provers.owners else []
  in
  let inverts =
    block_hints env info
      (Hhlib.sort_uniq Stdlib.compare
         (info.Provers.inversions @ info.Provers.cases))
  in
  let filter_consts =
    List.filter (fun r -> match r with Names.GlobRef.ConstRef(_) -> true | _ -> false)
  in
  (List.map globref_to_econstr (locate_globals deps),
   List.map globref_to_const (filter_consts (locate_globals defs)),
   locate_inductives inverts,
   List.map Id.of_string (local_deps @ owners))

(* Backward dependency closure: extend `s` with all the hypotheses that
   the hypotheses in `s` depend on (through their types and bodies). *)
let rec close_deps env sigma s =
  let s' =
    Id.Set.fold
      begin fun id acc ->
        match EConstr.lookup_named id env with
        | decl -> Id.Set.union acc (Termops.global_vars_set_of_decl env sigma decl)
        | exception Not_found -> acc
      end
      s s
  in
  if Id.Set.equal s s' then s else close_deps env sigma s'

(* The local hypotheses not needed by the ATP proof: neither used as
   premises (`used_ids`) nor depended upon by a used premise or by the
   goal. Clearing them before reconstruction considerably speeds up
   proof search (issue #118). Section variables are never cleared. *)
let hyps_to_clear env sigma gl used_ids =
  if not !Opt.clear_unused then
    []
  else
    let seed =
      List.fold_right Id.Set.add used_ids
        (Termops.global_vars_set env sigma (Proofview.Goal.concl gl))
    in
    let keep = close_deps env sigma seed in
    let section_ids =
      List.fold_right
        (fun d -> Id.Set.add (Named.Declaration.get_id d))
        (Environ.named_context (Global.env ())) Id.Set.empty
    in
    List.filter_map
      begin fun decl ->
        let id = Named.Declaration.get_id decl in
        if Id.Set.mem id keep || Id.Set.mem id section_ids then None
        else Some id
      end
      (List.rev (Proofview.Goal.hyps gl))

let check_goal_prop gl =
  let env = Proofview.Goal.env gl in
  let evmap = Proofview.Goal.sigma gl in
  let tp =
    EConstr.to_constr evmap (Retyping.get_type_of env evmap (Proofview.Goal.concl gl))
  in
  match Constr.kind tp with
  | Sort s -> Sorts.is_prop s || Sorts.is_sprop s
  | _ -> false

(* Whether eliminating a hypothesis whose type is in the family [ind] calls
   for the dependent tactics ("dep: on", [sdepinvert]).  Decided from the
   declarations of the global environment [env] alone, never from an ATP
   core, in two cases:
   - an indexed data family: [ind] has an index and its arity sort is neither
     Prop nor SProp; a sort-polymorphic family, whose arity sort is a sort
     variable, counts as data, since it can be instantiated outside Prop;
   - [ind], of any sort, has an index whose type, after head reduction in the
     context of the parameters and the earlier indices, is an inductive with
     a constructor that has a field whose type depends on an earlier field
     (an index of type [{n : nat & fin n}], for one).  Matching an index
     against such a constructor may need dependent injectivity, which is
     Eqdep.Eq_rect_eq.eq_rect_eq in Rocq.  Only the inductive at the head of
     an index type is examined, not the inductives in its arguments. *)
let needs_dep_elim env ind =
  let (_, mip) = Inductive.lookup_mind_specif env ind in
  let indexed_data =
    mip.mind_nrealargs > 0 &&
    not (Sorts.is_prop mip.mind_sort || Sorts.is_sprop mip.mind_sort)
  in
  let index_type_has_dependent_field env ty =
    match Constr.kind (fst (Constr.decompose_app (Reduction.whd_all env ty))) with
    | Ind (ind', _) ->
       let (_, mip') = Inductive.lookup_mind_specif env ind' in
       List.exists (ctor_has_dependent_field mip')
         (List.init (Array.length mip'.mind_nf_lc) Fun.id)
    | _ -> false
  in
  (* The index declarations, outermost first, each checked in the context of
     the parameters and the earlier indices. *)
  let rec dependent_index env = function
    | [] -> false
    | decl :: rest ->
       (Rel.Declaration.is_local_assum decl &&
          index_type_has_dependent_field env (Rel.Declaration.get_type decl))
       || dependent_index (Environ.push_rel decl env) rest
  in
  let (indices, params) = List.chop mip.mind_nrealdecls mip.mind_arity_ctxt in
  indexed_data || dependent_index (Environ.push_rel_context params env) (List.rev indices)

(* The family of the type [ty], after head reduction, if it is in one. *)
let head_inductive env sigma ty =
  let hd = fst (EConstr.decompose_app sigma (Reductionops.whd_all env sigma ty)) in
  if EConstr.isInd sigma hd then Some (fst (EConstr.destInd sigma hd)) else None

(* The hypotheses of the goal [gl] that the ATP core [info] says the prover
   inverted, in context order, each with whether its family needs dependent
   elimination ([needs_dep_elim]): every hypothesis of a local fact
   ($_hinv_h$...) of the core, and every hypothesis whose type the core states
   ($_typeof_h, or the bare proof name h) and whose type, after head
   reduction, is in a family whose inverse ($_inversion_<ind> or
   $_inversion_<ind>$<n>) the core names.  A hypothesis cleared before the
   batches is not in the context of [gl], so it is not one of them. *)
let directed_hyps info gl =
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  (* Among the inversion hints [get_tac_args] has resolved already, so
     resolving them cannot fail here, inside the tactics. *)
  let families = locate_inductives info.Provers.inversion_premises in
  let inverted s = List.exists (fun h -> h.Atp_names.hinv_owner = s) info.Provers.hinvs in
  let typed s = List.mem s info.Provers.typed_names in
  List.filter_map
    begin fun decl ->
      let id = Named.Declaration.get_id decl in
      let s = Id.to_string id in
      let family = lazy (head_inductive env sigma (Named.Declaration.get_type decl)) in
      let in_families () =
        match Lazy.force family with
        | Some ind -> List.exists (Ind.CanOrd.equal ind) families
        | None -> false
      in
      if inverted s || (typed s && in_families ()) then
        Some (id, match Lazy.force family with
                  | Some ind -> needs_dep_elim (Global.env ()) ind
                  | None -> false)
      else
        None
    end
    (List.rev (Proofview.Goal.hyps gl))

(* The tactics of [batch], each run on every goal left by the directed steps
   on the hypotheses of [hyps] (as returned by [directed_hyps]), in order:
   [sinvert h], or [sdepinvert h] when the family of [h] needs dependent
   elimination.  Such a tactic succeeds only if it closes every goal the
   steps leave, so trivially when they leave none, as for a hypothesis in an
   empty fiber.  Its name is the one place that renders it as it is written
   in a proof script, [step; ...; step; tactic], to which [tactic_with_args]
   appends the arguments of [tactic].  A step can consume or rename a
   hypothesis that a later step names, as when inverting [h] substitutes away
   an equation on the index of [h], and a hypothesis whose type has no
   inductive head gets [sinvert]; a step that then fails makes the tactics of
   the batch fail in the ordinary way, and the next batch runs. *)
let directed_batch hyps batch =
  let steps =
    List.map
      begin fun (id, dep) ->
        let name = if dep then "sdepinvert" else "sinvert" in
        (Utils.ltac_apply ("Tactics." ^ name) [Utils.mk_tac_arg_id id],
         name ^ " " ^ Id.to_string id)
      end
      hyps
  in
  let prefix = List.fold_left (fun acc (tac, _) -> acc <*> tac) Tacticals.tclIDTAC steps in
  List.map
    (fun (tac, name) -> (prefix <*> tac, String.concat "; " (List.map snd steps @ [name])))
    batch

(***************************************************************************************)

(* What one reconstruction attempt runs with: the arguments the tactics take
   from the ATP core and the hypotheses cleared before they run. *)
type reconstruction_args = {
  ra_deps : EConstr.t list;
  ra_defs : Constant.t list;
  ra_inverts : inductive list;
  ra_clear : Id.t list;
}

(* The reconstruction tactics, each with its name as it is written in a proof
   script, without its arguments, in the groups that [run_tactics] orders
   into batches. *)
type reconstruction_tactics = {
  rt_pretactics : (unit Proofview.tactic * string) list;
  rt_first : (unit Proofview.tactic * string) list;
  rt_general : (unit Proofview.tactic * string) list list;
  rt_dep_batch : (unit Proofview.tactic * string) list;
  rt_legacy : (unit Proofview.tactic * string) list list;
}

(* The reconstruction tactics for [args]: each uses the dependencies and is
   given the definitions to unfold and the inversion hints. *)
let reconstruction_tactics { ra_deps = deps; ra_defs = defs; ra_inverts = inverts; _ } =
  let mkopts opts =
    let opts =
      if defs <> [] then { opts with s_unfolding = SSome defs } else opts
    in
    if inverts <> [] then { opts with s_inversions = SSome inverts } else opts
  in
  let use_deps =
    Generalize.generalize deps <*>
      Tacticals.tclDO (List.length deps) (Tactics.intro_move None Logic.MoveFirst)
  in
  let rhauto =
    usolve (use_deps <*> sauto (mkopts (hauto_s_opts ())))
  and rqauto =
    usolve (use_deps <*> sauto (mkopts (qauto_s_opts ())))
  and rhlqauto =
    usolve (use_deps <*> sauto (mkopts
                                  (set_quick_opts true
                                     (set_eager_opts false (hauto_s_opts ())))))
  and rhcrush =
    usolve (use_deps <*> scrush (mkopts (hauto_s_opts ())))
  and rhfcrush =
    usolve (use_deps <*> fcrush (mkopts (hauto_s_opts ())))
  and rqblast =
    usolve (use_deps <*> qblast (mkopts (default_s_opts ())))
  and rhecrush =
    usolve (use_deps <*> ecrush (mkopts (hauto_s_opts ())))
  and rlhauto =
    usolve (use_deps <*> sauto (mkopts (set_eager_opts false (hauto_s_opts ()))))
  and rhauto_l_nodrew =
    usolve (use_deps <*> sauto (mkopts
                                  { (set_eager_opts false (hauto_s_opts ())) with
                                    s_directed_rewriting = false}))
  and rhdauto6_lq =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_quick_opts true
                        (set_eager_opts false (hauto_s_opts ()))) with
                     s_limit = 6; s_depth_cost_model = true }))
  and rhdauto6_lq_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_quick_opts true
                        (set_eager_opts false (hauto_s_opts ()))) with
                     s_limit = 6; s_depth_cost_model = true;
                     s_directed_rewriting = false }))
  and rhdauto4 =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (hauto_s_opts ()) with
                     s_limit = 4; s_depth_cost_model = true }))
  and rlqdauto4 =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_eager_opts false (qauto_s_opts ())) with
                     s_limit = 4; s_depth_cost_model = true }))
  and rlqdauto4_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_eager_opts false (qauto_s_opts ())) with
                     s_limit = 4; s_depth_cost_model = true;
                     s_directed_rewriting = false }))
  and rhbauto =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_brefl_opts true (hauto_s_opts ()))))
  and rhbauto_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_brefl_opts true (hauto_s_opts ())) with
                     s_directed_rewriting = false }))
  and rhbauto_norew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_rew_opts false
                      (set_brefl_opts true (hauto_s_opts ())))))
  and rhauto_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts { (hauto_s_opts ()) with s_directed_rewriting = false }))
  and rhfcrush_nodrew =
    usolve (use_deps <*>
              fcrush
                (mkopts { (hauto_s_opts ()) with s_directed_rewriting = false }))
  and rhauto_norew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_rew_opts false (hauto_s_opts ()))))
  and rhauto_lq_norew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_quick_opts true
                      (set_eager_opts false
                         (set_rew_opts false (hauto_s_opts ()))))))
  and rhauto_lq_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_quick_opts true
                        (set_eager_opts false
                           (hauto_s_opts ()))) with
                     s_directed_rewriting = false}))
  and rhbauto_lq =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_quick_opts true
                      (set_eager_opts false
                         (set_brefl_opts true (hauto_s_opts ()))))))
  and rhbauto_lq_nodrew =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_quick_opts true
                        (set_eager_opts false
                           (set_brefl_opts true (hauto_s_opts ())))) with
                     s_directed_rewriting = false }))
  and rhdauto_lq_dep =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_dep_opts true
                      (set_quick_opts true
                         (set_eager_opts false (hauto_s_opts ()))))))
  and rhauto_dep =
    usolve (use_deps <*>
              sauto (mkopts (set_dep_opts true (hauto_s_opts ()))))
  and rsdauto_lq_dep =
    usolve (use_deps <*>
              sauto
                (mkopts
                   (set_dep_opts true
                      (set_quick_opts true
                         (set_eager_opts false (default_s_opts ()))))))
  and rsauto_dep =
    usolve (use_deps <*>
              sauto (mkopts (set_dep_opts true (default_s_opts ()))))
  and rhbfcrush =
    usolve (use_deps <*> fcrush (mkopts (set_brefl_opts true (hauto_s_opts ()))))
  and rhbfcrush_nodrew =
    usolve (use_deps <*> fcrush (mkopts
                                   { (set_brefl_opts true (hauto_s_opts ())) with
                                     s_directed_rewriting = false }))
  and rheauto =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_quick_opts true
                        (set_eager_opts false (hauto_s_opts ()))) with
                     s_exhaustive = true; s_limit = 2; s_depth_cost_model = true }))
  and rhbauto4000 =
    usolve (use_deps <*>
              sauto
                (mkopts
                   { (set_brefl_opts true (hauto_s_opts ())) with
                     s_limit = 4000 }))
  and reauto =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Tacticals.tclSOLVE [ Eauto.gen_eauto [] (Some []) ])
  and rcongruence =
    usolve (use_deps <*> scongruence (mkopts (default_s_opts ())))
  and rfirstorder =
    usolve (use_deps <*> sfirstorder (mkopts (default_s_opts ())))
  and rtrivial =
    usolve (use_deps <*> strivial (mkopts (default_s_opts ())))
  and rreasy () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrreasy" [])
  and rrsimple () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrsimple" [])
  and rrcrush () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrcrush" [])
  and rryelles4 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrryelles4" [])
  and rryelles6 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrryelles6" [])
  and rrhreconstr4 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrhreconstr4" [])
  and rrhreconstr6 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrhreconstr6" [])
  and rryreconstr () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrryreconstr" [])
  and rrblast () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrblast" [])
  and rrscrush () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrscrush" [])
  and rrhrauto4 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrhrauto4" [])
  and rrexhaustive1 () =
    usolve (use_deps <*>
              sinit (mkopts (hauto_s_opts ())) <*>
              Utils.ltac_apply "Reconstr.qrrexhaustive1" [])
  in
  let pretactics =
    [ (reauto, "srun (eauto)"); (rcongruence, "scongruence");
      (rtrivial, "strivial"); (rfirstorder, "sfirstorder") ]
  in
  let first =
    [ (rhauto, "hauto");
      (rqauto, "qauto");
      (rhfcrush, "hfcrush");
      (rhlqauto, "hauto lq: on")
    ]
  in
  let general = [
      [ (rhcrush, "hcrush");
        (rhbauto, "hauto brefl: on");
        (rhauto_lq_nodrew, "hauto lq: on drew: off");
        (rhecrush, "hecrush")
      ];
      [ (rhdauto6_lq, "hauto depth: 6 lq: on");
        (rlqdauto4, "qauto depth: 4 l: on");
        (rqblast, "qblast");
        (rlhauto, "hauto l: on")
      ];
      [ (rhauto_nodrew, "hauto drew: off");
        (rhfcrush_nodrew, "hfcrush drew: off");
        (rhdauto4, "hauto depth: 4");
        (rhauto_l_nodrew, "hauto l: on drew: off")
      ];
      [ (rhbauto_lq, "hauto brefl: on lq: on");
        (rhbfcrush, "hfcrush brefl: on");
        (rheauto, "hauto depth: 2 lq: on exh: on");
        (rhbauto4000, "hauto limit: 4000 brefl: on")
      ];
      [ (rhauto_norew, "hauto rew: off");
        (rlqdauto4_nodrew, "qauto depth: 4 l: on drew: off");
        (rhauto_lq_norew, "hauto lq: on rew: off");
        (rhdauto6_lq_nodrew, "hauto depth: 6 lq: on drew: off")
      ];
      [ (rhbauto_lq_nodrew, "hauto brefl: on lq: on drew: off");
        (rhbfcrush_nodrew, "hfcrush brefl: on drew: off");
        (rhbauto_nodrew, "hauto brefl: on drew: off");
        (rhbauto_norew, "hauto brefl: on rew: off")
      ];
  ]
  in
  let dep_batch =
    [ (rhdauto_lq_dep, "hauto lq: on dep: on");
      (rhauto_dep, "hauto dep: on");
      (rsdauto_lq_dep, "sauto lq: on dep: on");
      (rsauto_dep, "sauto dep: on")
    ]
  in
  (* The legacy batches need the Ltac tactics of Reconstr, and are left out
     when they are not loaded. *)
  let legacy =
    catch_errors
      begin fun () ->
        [ [ (rreasy (), "srun (Reconstr.rreasy)");
            (rrsimple (), "srun (Reconstr.rrsimple)");
            (rrcrush (), "srun (Reconstr.rrcrush)");
            (rryelles4 (), "srun (Reconstr.rryelles4)") ];
          [ (rrblast (), "srun (Reconstr.rrblast)");
            (rrscrush (), "srun (Reconstr.rrscrush)");
            (rryreconstr (), "srun (Reconstr.rryreconstr)");
            (rrhreconstr4 (), "srun (Reconstr.rrhreconstr4)") ];
          [ (rryelles6 (), "srun (Reconstr.rryelles6)");
            (rrhreconstr6 (), "srun (Reconstr.rrhreconstr6)");
            (rrhrauto4 (), "srun (Reconstr.rrhrauto4)");
            (rrexhaustive1 (), "srun (Reconstr.rrexhaustive1)") ] ]
      end
      (fun _ -> [])
  in
  { rt_pretactics = pretactics; rt_first = first; rt_general = general;
    rt_dep_batch = dep_batch; rt_legacy = legacy }

(* Runs the reconstruction tactics for [args] on the goal after clearing
   [args.ra_clear]: the pretactics, then the numbered batches, each under
   [Opt.reconstr_timelimit], until a tactic succeeds.  [directed] gives the
   hypotheses of the cleared goal to invert in the batch of
   [Opt.directed_inversion] (see [directed_hyps]); it is not called with the
   option off.  The callbacks are those of [reconstruct], except that
   [on_success] receives the winning tactic only. *)
let run_tactics args directed ~on_cleared ~on_batches ~on_success ~on_failure ~on_batch =
  let table = reconstruction_tactics args in
  (* The batches between the first and the legacy ones: the general batches,
     then the batch of the "dep: on" tactics, which [Opt.dep_routing] moves
     to the front when an inversion hint needs dependent elimination. *)
  let middle =
    if !Opt.dep_routing &&
         List.exists (needs_dep_elim (Global.env ())) args.ra_inverts then
      table.rt_dep_batch :: table.rt_general
    else
      table.rt_general @ [table.rt_dep_batch]
  in
  (* The batch of [Opt.directed_inversion], placed right after the first
     batch: the first batch after the directed steps, when there are one to
     three hypotheses to invert in the cleared goal [gl]. *)
  let directed_batches gl =
    if !Opt.directed_inversion then
      match directed gl with
      | [] -> []
      | hyps when List.length hyps > 3 -> []
      | hyps -> [directed_batch hyps table.rt_first]
    else
      []
  in
  let run limit tacs f_success f_failure =
    Hhpartac.partac limit (List.map fst tacs)
      begin fun k tac ->
        if k >= 0 then
          let name = snd (List.nth tacs k) in
          (* The worker only reports which tactic succeeded. The tactic must be
             replayed in the parent process to produce the proof term, and that
             replay can still fail. Restore the original goal and continue with
             the remaining reconstruction batches in that case. *)
          Proofview.tclORELSE
            (Proofview.tclBIND tac
               begin fun result ->
                 f_success name;
                 Proofview.tclUNIT result
               end)
            (fun _ -> f_failure ())
        else
          f_failure ()
      end
  in
  let rec hlp k lst =
    match lst with
    | [] -> Tacticals.tclZEROMSG (Pp.str "Every reconstruction batch failed.")
    | tacs :: ts ->
       on_batch k;
       run !Opt.reconstr_timelimit tacs on_success
         begin fun () ->
           hlp (k + 1) ts
         end
  in
  (* The hypotheses are cleared once, before the first batch, so the workers
     of every batch start from the cleared goal.  When the clearing or every
     batch fails, [on_failure] runs on the goal as it was before clearing. *)
  Proofview.tclORELSE
    ((if args.ra_clear = [] then Tacticals.tclIDTAC else Tactics.clear args.ra_clear) <*>
       Proofview.Goal.enter
         begin fun gl ->
           on_cleared
             (List.rev_map Named.Declaration.get_id (Proofview.Goal.hyps gl));
           let tactics =
             table.rt_first :: directed_batches gl @ middle @ table.rt_legacy
           in
           on_batches (List.length tactics);
           run 1 table.rt_pretactics on_success
             begin fun () ->
               hlp 1 tactics
             end
         end)
    (fun _ -> try_tactic on_failure)

(* The winning tactic [tac] with the arguments it ran with, as it is written
   in a proof script: [tac[ use: ...][ unfold: ...][ inv: ...]], without the
   clearing of [args.ra_clear] and without a final period. *)
let tactic_with_args sigma args tac =
  tac ^
    mk_lst_str " use:" (List.map (Utils.constr_to_string sigma) args.ra_deps) ^
      mk_lst_str " unfold:" (List.map Utils.constant_to_string args.ra_defs) ^
        mk_lst_str " inv:" (List.map Utils.inductive_to_string args.ra_inverts)

(* One reconstruction attempt of the goal [gl] from the ATP output [info].
   The interactive hammer and the evaluation replay both go through it, so
   they cannot drift apart. [on_start] is called before the tactics run,
   [on_cleared] with the named context of the goal, in context order, once
   [args.ra_clear] is cleared and before the first batch, [on_batches] next
   with the number of numbered batches the attempt has (batch 0, the
   pretactics, not counted), [on_success] with the winning tactic,
   [on_failure], on the goal as it was before clearing, when the clearing or
   every batch failed, and [on_batch] before each numbered batch. *)
let reconstruct env sigma gl info ~on_start ~on_cleared ~on_batches ~on_success ~on_failure ~on_batch =
  let (deps, defs, inverts, used_ids) = get_tac_args env info in
  let args =
    { ra_deps = deps; ra_defs = defs; ra_inverts = inverts;
      ra_clear = hyps_to_clear env sigma gl used_ids }
  in
  on_start args;
  run_tactics args (directed_hyps info)
    ~on_cleared ~on_batches ~on_success:(on_success args) ~on_failure ~on_batch

(* Runs jobs from `seq` in parallel, each invoking one ATP on the
   premises returned by its selection function. Each element of `seq`
   is: (index, (prover description, enabled, enabled option ref,
   selection function)). *)
(* Reports the prover that succeeded and what it used.  Both prover paths end
   here so that the message, the minimization and the dependency listing stay
   in step; the greedy schedule reports from the parent, once the winner is
   known, rather than from each child that happened to finish. *)
let report_success pname info hyps deps goal =
  Msg.info (pname ^ " succeeded");
  let info =
    if List.length info.Provers.deps >= !Opt.minimize_threshold then
      Provers.minimize info hyps deps goal
    else
      info
  in
  let msg =
    Provers.prn_atp_info
      { info with
        Provers.inversions =
          block_hints (Global.env ()) info info.Provers.inversions }
  in
  if msg <> "" then
    Msg.info msg;
  info

let run_gs_provers hyps deps goal clean seq =
  let candidates = List.filter (fun (_, (_, enabled, _, _)) -> enabled) seq in
  let rec split_batch n lst acc =
    if n <= 0 then (List.rev acc, lst)
    else
      match lst with
      | [] -> (List.rev acc, [])
      | x :: xs -> split_batch (n - 1) xs (x :: acc)
  in
  let failure () =
    clean ();
    raise (HammerFailure "ATPs failed to find a proof.\nYou may try increasing the ATP time limit with 'Set Hammer ATPLimit N' (default: 20s).")
  in
  let run_batches tried candidates =
    match split_batch !Opt.gs_mode candidates [] with
    | [], _ -> failure ()
    | enabled_seq, _ ->
       let failed = ref [] in
       let report_failed idx =
         if not (List.mem idx !failed) then
           failed := idx :: !failed
       in
       let jobs =
         List.map
           begin fun (idx, (pname, enabled, pref, select)) progress ->
             if not enabled then
               begin
                 progress idx;
                 Unix._exit 1
               end;
             Opt.vampire_enabled := false;
             Opt.eprover_enabled := false;
             Opt.z3_enabled := false;
             Opt.cvc4_enabled := false;
             pref := true;
             Opt.parallel_mode := false;
             try
               let deps1 = select () in
               (* All hypotheses are always passed to the ATPs (only deps
                  are subject to premise selection) *)
               (* The schedule's own label names the premise selection this
                  slot used, which the prover itself knows nothing about. *)
               let (_, info) = Provers.predict deps1 hyps deps goal in
               (idx, pname, info)
             with
             | HammerError(msg) ->
                Msg.error ("Hammer error: " ^ msg);
                progress idx;
                Unix._exit 1
             | _ ->
                progress idx;
                Unix._exit 1
           end
           enabled_seq
       in
       let time = (float_of_int !Opt.atp_timelimit) *. 1.5 in
       Msg.info ("Running provers (" ^ string_of_int (List.length enabled_seq) ^ " threads)...");
       let ret =
         try
           Parallel.run_parallel report_failed (fun _ -> ()) time jobs
         with e ->
           clean (); raise e
       in
       match ret with
       | None, _ ->
          failure ()
       | Some (idx, pname, info), unfinished ->
          begin
            let unfinished_idx =
              List.map
                (fun pos -> fst (List.nth enabled_seq pos))
                unfinished
            in
            (* Explicit failure reports take precedence because [unfinished]
               is deliberately an over-approximation. *)
            let preempted =
              List.filter
                (fun unfinished_idx ->
                   unfinished_idx <> idx &&
                   not (List.mem unfinished_idx !failed))
                unfinished_idx
            in
            clean ();
            let info = report_success pname info hyps deps goal in
            (idx :: (!failed @ tried), preempted, info)
          end
  in
  run_batches [] candidates

let greedy_predictor_sequence () =
  [("CVC4 (nbayes-128)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "nbayes", 128);
   ("Vampire (knn-1024)", !Opt.vampire_enabled, Opt.vampire_enabled, "knn", 1024);
   ("CVC4 (knn-64)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "knn", 64);
   ("CVC4 (knn-256)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "knn", 256);
   ("Vampire (nbayes-64)", !Opt.vampire_enabled, Opt.vampire_enabled, "nbayes", 64);
   ("CVC4 (nbayes-256)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "nbayes", 256);
   ("Eprover (nbayes-64)", !Opt.eprover_enabled, Opt.eprover_enabled, "nbayes", 64);
   ("Z3 (nbayes-128)", !Opt.z3_enabled, Opt.z3_enabled, "nbayes", 128);
   ("Vampire (knn-64)", !Opt.vampire_enabled, Opt.vampire_enabled, "knn", 64);
   ("CVC4 (nbayes-32)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "nbayes", 32);
   ("CVC4 (nbayes-1024)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "nbayes", 1024);
   ("Z3 (nbayes-32)", !Opt.z3_enabled, Opt.z3_enabled, "nbayes", 32);
   ("Vampire (nbayes-128)", !Opt.vampire_enabled, Opt.vampire_enabled, "nbayes", 128);
   ("Eprover (knn-128)", !Opt.eprover_enabled, Opt.eprover_enabled, "knn", 128);
   ("Vampire (nbayes-32)", !Opt.vampire_enabled, Opt.vampire_enabled, "nbayes", 32);
   ("Z3 (knn-64)", !Opt.z3_enabled, Opt.z3_enabled, "knn", 64);
   ("Vampire (knn-256)", !Opt.vampire_enabled, Opt.vampire_enabled, "knn", 256);
   ("Eprover (nbayes-32)", !Opt.eprover_enabled, Opt.eprover_enabled, "nbayes", 32);
   ("Z3 (nbayes-64)", !Opt.z3_enabled, Opt.z3_enabled, "nbayes", 64);
   ("CVC4 (nbayes-64)", !Opt.cvc4_enabled, Opt.cvc4_enabled, "nbayes", 64);
   ("Eprover (nbayes-256)", !Opt.eprover_enabled, Opt.eprover_enabled, "nbayes", 256);
   ("Vampire (nbayes-1024)", !Opt.vampire_enabled, Opt.vampire_enabled, "nbayes", 1024);
   ("Z3 (nbayes-1024)", !Opt.z3_enabled, Opt.z3_enabled, "nbayes", 1024)]

(* The order fixes the indices [do_choice] launches its jobs under, so
   [retry_available] must compute retry availability from this very sequence:
   a membership or order mismatch would test indices that no longer correspond
   to the launched jobs. *)
let choice_prover_sequence () =
  [("CVC4", !Opt.cvc4_enabled, Opt.cvc4_enabled);
   ("Vampire", !Opt.vampire_enabled, Opt.vampire_enabled);
   ("Eprover", !Opt.eprover_enabled, Opt.eprover_enabled);
   ("Z3", !Opt.z3_enabled, Opt.z3_enabled)]

let greedy_selected_deps ctx pred_method preds_num fname =
  let predicted = Features.run_predict ctx fname preds_num pred_method in
  Features.merge_def_slots ctx preds_num predicted

let dump_deps ctx hyps goal =
  (* Dumping is parameterized by [Opt.predict_method] and
     [Opt.predictions_num] (not by the greedy ATP search schedule), so callers
     such as [hammer_hook] can generate distinct problem sets for each
     requested predictor/count even when GSMode is enabled. *)
  Features.predict ctx hyps goal

let do_predict ctx tried hyps deps goal =
  if !Opt.gs_mode > 0 then
    let fname = Features.extract ctx hyps goal in
    let seq =
      List.mapi
        begin fun idx (pname, enabled, pref, pred_method, preds_num) ->
          (idx,
           (pname, enabled && not (List.mem idx tried), pref,
            fun () -> greedy_selected_deps ctx pred_method preds_num fname))
        end
        (greedy_predictor_sequence ())
    in
    let clean () = Features.clean fname in
    run_gs_provers hyps deps goal clean seq
  else (* Opts.gs_mode = 0 *)
    let deps1 = Features.predict ctx hyps goal in
    let (pname, info) = Provers.predict deps1 hyps deps goal in
    ([], [], report_success pname info hyps deps goal)

let do_choice tried hyps deps goal lems =
  (* ATP premises are selected from [deps], so append any requested lemmas
     missing from the search results (e.g. because of the search blacklist or a
     module filter). *)
  let deps =
    let names = Hhlib.strset_from_lst (List.map Hh_term.get_hhdef_name deps) in
    deps @
      List.filter
        (fun lem -> not (Hhlib.StringSet.mem (Hh_term.get_hhdef_name lem) names))
        lems
  in
  let deps1 = Features.choose_given_lemmas hyps deps lems goal in
  if !Opt.gs_mode > 0 then
    let seq =
      List.mapi
        (fun idx (pname, enabled, pref) ->
           (idx, (pname, enabled && not (List.mem idx tried), pref, fun () -> deps1)))
        (choice_prover_sequence ())
    in
    run_gs_provers hyps deps goal (fun () -> ()) seq
  else (* Opts.gs_mode = 0 *)
    let (pname, info) = Provers.predict deps1 hyps deps goal in
    ([], [], report_success pname info hyps deps goal)

let try_sauto () =
  if !Opt.sauto_timelimit = 0 then
    Proofview.tclZERO (Failure "timeout")
  else
    Tacbest.run_best !Opt.sauto_timelimit (Tacbest.hammer_pretactics ()) []
      begin fun str tac ->
        Msg.info ("Replace the hammer tactic with: " ^ str);
        tac
      end
      begin fun () ->
        Proofview.tclZERO (Failure "timeout")
      end

(***************************************************************************************)

let provers_detected = ref false

let hammer_main_tac env sigma gl mode =
  let (goal, hyps, defs) = get_goal_context env sigma gl in
  let run_provers =
    match mode with
    | Prediction ->
       let ctx = make_extraction_ctx hyps defs goal in
       fun tried -> do_predict ctx tried hyps defs goal
    | Choice glems ->
       fun tried ->
         (* An empty lemma list is allowed: then the premises are the
            definitions directly referenced by the goal or the hypotheses. *)
         do_choice tried hyps defs goal (get_given_lemmas env sigma glems)
  in
  let reconstruction_failure_msg =
    "proof reconstruction failed.\nYou may try increasing the reconstruction time limit with 'Set Hammer ReconstrLimit N' (default: 5s).\nOther options are to disable the ATP which found this proof (Unset Hammer CVC4/Vampire/Eprover/Z3), or try to prove the goal manually using the displayed dependencies. Note that if the proof found by the ATP is inherently classical, it can never be reconstructed with CoqHammer's intuitionistic proof search procedure. As a last resort, you may also try enabling legacy reconstruction tactics with 'From Hammer Require Reconstr'."
  in
  let retry_available tried =
    !Opt.gs_mode > 0 &&
    let candidates =
      match mode with
      | Prediction ->
         List.mapi
           (fun idx (_, enabled, _, _, _) -> (idx, enabled))
           (greedy_predictor_sequence ())
      | Choice _ ->
         List.mapi
           (fun idx (_, enabled, _) -> (idx, enabled))
           (choice_prover_sequence ())
    in
    List.exists (fun (idx, enabled) -> enabled && not (List.mem idx tried)) candidates
  in
  if !Opt.debug_mode then
    Msg.info ("Found " ^ string_of_int (List.length defs) ^
                " accessible Coq objects.");
  (* Every round adds at least its winner to [tried], and a candidate is
     launched at most twice: once fresh and once more after preemption. *)
  let rec attempt round tried once =
    let (attempt_ids, preempted, info) =
      Opt.with_temp_dir (fun () -> run_provers tried)
    in
    let promoted =
      List.filter (fun idx -> List.mem idx once) preempted
    in
    let tried' = promoted @ attempt_ids @ tried in
    let once' =
      List.filter
        (fun idx ->
           not (List.mem idx promoted) && not (List.mem idx attempt_ids))
        once @
      List.filter (fun idx -> not (List.mem idx once)) preempted
    in
    let retry_exists = retry_available tried' in
    let can_retry = retry_exists && round < !Opt.reconstr_retries in
    reconstruct env sigma gl info
      ~on_start:(fun _ -> Msg.info ("Reconstructing the proof..."))
      ~on_cleared:ignore
      ~on_batches:ignore
      ~on_success:begin fun args tac ->
        let sclear =
          match args.ra_clear with
          | [] -> ""
          | ids -> "clear " ^ String.concat " " (List.map Id.to_string ids) ^ ".\n\t"
        in
        Msg.info ("Tactic " ^ tac ^ " succeeded.");
        Msg.info ("Replace the hammer tactic with:\n\t" ^ sclear ^
                    tactic_with_args sigma args tac ^ ".")
      end
      ~on_failure:begin fun () ->
        if can_retry then
          begin
            Msg.info "Proof reconstruction failed for this ATP proof; trying another ATP proof...";
            attempt (round + 1) tried' once'
          end
        else
          let msg =
            if retry_exists && round >= !Opt.reconstr_retries then
              reconstruction_failure_msg ^
              "\nYou may allow more ATP-proof retries with 'Set Hammer ReconstrRetries N' (default: 3)."
            else
              reconstruction_failure_msg
          in
          raise (HammerFailure msg)
      end
      ~on_batch:begin fun k ->
        Msg.info ("Trying reconstruction batch " ^ string_of_int k ^ "...")
      end
  in
  attempt 0 [] []

let hammer_tac mode =
  Proofview.Goal.enter
    begin fun gl ->
    let env = Proofview.Goal.env gl in
    let sigma = Proofview.Goal.sigma gl in
    Proofview.tclORELSE
      (try_sauto ())
      begin fun _ ->
        try_tactic begin fun () ->
          if not !provers_detected then
            begin
              Msg.info "Detecting provers...";
              if not (Provers.detect ()) then
                Tacticals.tclZEROMSG (Pp.str "No ATPs found. See https://coqhammer.github.io for instructions on how to install the provers.")
              else
                begin
                  provers_detected := true;
                  hammer_main_tac env sigma gl mode
                end
            end
          else
            hammer_main_tac env sigma gl mode
        end
      end
    end

let predict_tac n pred_method =
  try_goal_tactic
    begin fun gl ->
      let env = Proofview.Goal.env gl in
      let sigma = Proofview.Goal.sigma gl in
      let (goal, hyps, defs) = get_goal_context env sigma gl in
      if !Opt.debug_mode then
        Msg.info ("Found " ^ string_of_int (List.length defs) ^ " accessible Coq objects.");
      if pred_method <> "knn" && pred_method <> "nbayes" then
        Msg.error "Invalid prediction method"
      else if n <= 0 then
        Msg.error "The number of predictions must be positive"
      else
        begin
          let old_pred_method = !Opt.predict_method
          and old_n = !Opt.predictions_num in
          Opt.predict_method := pred_method;
          Opt.predictions_num := n;
          let restore () =
            Opt.predict_method := old_pred_method;
            Opt.predictions_num := old_n
          in
          try
            let ctx = make_extraction_ctx hyps defs goal in
            let defs1 = Opt.with_temp_dir (fun () -> Features.predict ctx hyps goal) in
            restore ();
            Msg.notice (Hhlib.sfold Hh_term.get_hhdef_name ", " defs1)
          with e ->
            restore (); raise e
        end;
      Tacticals.tclIDTAC
    end

let hammer_features_tac () =
  try_goal_tactic
    begin fun gl ->
      let env = Proofview.Goal.env gl in
      let sigma = Proofview.Goal.sigma gl in
      let (goal, hyps, defs) = get_goal_context env sigma gl in
      let ctx = Features.make_selection_ctx hyps defs goal in
      let features = Features.get_query_features ctx hyps goal in
      Msg.notice (Hhlib.sfold (fun x -> x) ", " features);
      Tacticals.tclIDTAC
    end

let hammer_print name =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let glob = Utils.get_global name in
    let (_, (const, opaque, kind, ty, trm, _)) =
      hhdef_of_global env sigma glob
    in
    Msg.notice (Hh_term.string_of_hhterm const ^ " = ");
    Msg.notice (Hh_term.string_of_hhterm (Hh_term.force_hhterm trm));
    Msg.notice (" : " ^ Hh_term.string_of_hhterm (Hh_term.force_hhterm ty));
    Msg.notice (" : " ^ Hh_term.string_of_hhterm kind);
    if opaque then Msg.notice ("(opaque)")
  with Not_found ->
    Msg.error ("Not found: " ^ name)

(* The name of the global [name0] in the translation, and the declarations
   of the environment ([get_defs]).  [Not_found] when there is no such
   global. *)
let global_declarations env sigma name0 =
  let glob = Utils.get_global name0 in
  let (_, def) = hhdef_of_global env sigma glob in
  (Hh_term.get_hhdef_name def, get_defs env sigma)

(* The name of the global [name0] in the translation, with the translation
   state prepared to translate it afresh: its entry and the caches of the
   declarations dropped ([Coq_transl.remove_def]), and the declarations of
   the environment added again ([Coq_transl.reinit]), read under the current
   settings.  [Not_found] when there is no such global. *)
let prepare_declaration env sigma name0 =
  let (name, defs) = global_declarations env sigma name0 in
  Coq_transl.remove_def name;
  Coq_transl.reinit defs;
  name

(* Print the line [line n a] for each axiom [n] of the translation of the
   global [name0], [a] its formula, with the translation state prepared by
   [prepare_declaration]. *)
let print_translation line name0 =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let name = prepare_declaration env sigma name0 in
    List.iter
      begin fun (n, a) ->
        if not (Hhlib.string_begins_with n "_HAMMER_") then
          Msg.notice (line n a)
      end
      (Coq_transl.translate name)
  with Not_found ->
    Msg.error ("Not found: " ^ name0)

let hammer_transl =
  print_translation (fun n a -> n ^ ": " ^ Coqterms.string_of_coqterm a)

(* The clause estimate of the asserted formula [fm]
   ([Spec_rules.clause_estimate]): "clauses=<c> literals=<l>", or "unknown"
   where the estimator does not understand [fm]. *)
let estimate_text fm =
  match Spec_rules.clause_estimate Spec_rules.Positive fm with
  | Some (clauses, literals) ->
     Printf.sprintf "clauses=%d literals=%d" clauses literals
  | None -> "unknown"

(* Print the clause estimate of each axiom of the translation of the global
   [name0], as [hammer_transl] prints its formula. *)
let hammer_estimate_transl =
  print_translation (fun n a -> n ^ ": " ^ estimate_text a)

(* The lines of the diagnostic [Hammer_spec_template] for the inductive
   [name] of the declarations: the template of its inverse at its own
   parameters, one item per line, or the reason it has none; after the line
   "refreshed", the template asked for a second time, which
   [Coq_transl.declaration_template] gives from its cache with fresh binder
   names; for each constructor the template names, its inductive and
   whether it has a dependent field, as the kernel records them
   ([Coq_erasure.ctor_inductive], [Coq_erasure.dependent_ctor]); the scope
   of optional output; for a template, the line "weaker guards: <n>", with
   [n] the fields of the template whose guard the simplified inverse states
   uncomputed at a solved field ([Coq_transl.weaker_guard_count]); and last
   the line "estimate: <estimate>", the clause estimate of the generic
   inverse that the translation states under the current settings
   ([estimate_text], [Coq_transl.generic_inverse]), assembled from the
   first copy of the template, or "estimate: no inverse" where the
   translation states none.  The fresh identifiers that assembling the
   inverse draws are given back, and nothing else of it is kept, so a
   later translation draws the same identifiers as without it.

   The template is translated as part of the translation of [name]
   ([Coq_transl.as_translation]), as the inverse is, and only its axioms are
   dropped.  A lift it mints stays registered with its axioms, as a lift of
   a translation does.  The ownership of lifts and the dependencies it
   delivers go to [name], as those of the inverse do in the translation of
   [name], which delivers them itself, and [Coq_transl.remove_def] drops
   them with the declaration.  A later translation that meets the lift's
   term reuses it and states its axioms again, as a second translation in
   one session would, so it differs from the translation alone in fresh
   identifiers only. *)
let spec_template_lines name =
  let open Spec_rules in
  let term = Coqterms.string_of_coqterm in
  let (constrs, params_num, ind_ty, _) =
    match Coq_erasure.get_inductive name with
    | Some decl -> decl
    | None -> raise (HammerError ("Not an inductive type: " ^ name))
  in
  let (template, refreshed) =
    Coq_transl.as_translation name (fun () ->
      let (template, _) = Coq_transl.declaration_template name in
      let (refreshed, _) = Coq_transl.declaration_template name in
      (template, refreshed))
  in
  let rec pattern_ctors p =
    match p with
    | PCtor (d, _, fs) -> d :: List.concat_map pattern_ctors fs
    | PVar _ | PStuck _ -> []
  in
  let formal_lines kind = function
    | Informative (x, Some g) -> [kind ^ " " ^ x ^ " : " ^ term g]
    | Informative (x, None) -> [kind ^ " " ^ x]
    | Proof (x, prop) -> [kind ^ " " ^ x; "proof " ^ term prop]
  in
  let template_lines tm =
    List.concat_map (formal_lines "param") tm.tm_params
    @ List.concat_map (formal_lines "formal") tm.tm_formals
    @ (match tm.tm_subject with Some x -> ["subject " ^ x] | None -> [])
    @ ["atom " ^ term tm.tm_atom]
    @ List.concat_map
        (fun br ->
           ["constructor " ^ br.br_ctor]
           @ List.map
               (function
                 | Field (x, g) -> "Field " ^ x ^ " : " ^ term g
                 | Payload prop -> "Payload " ^ term prop)
               br.br_telescope
           @ List.map (fun p -> "index " ^ string_of_pat p) br.br_indices
           @ (match br.br_spine with
              | Some s -> ["spine " ^ term s]
              | None -> [])
           @ List.map
               (fun entry ->
                  "recursive " ^ entry.re_family ^ " "
                  ^ (match entry.re_subject with Some x -> x | None -> "-")
                  ^ (if entry.re_same_params then " same " else " other ")
                  ^ match entry.re_indices with
                    | Some ps ->
                       "[" ^ String.concat "; " (List.map string_of_pat ps)
                       ^ "]"
                    | None -> "?")
               br.br_recursive)
        tm.tm_branches
  in
  let template_ctors tm =
    List.concat_map
      (fun br ->
         br.br_ctor
         :: List.concat_map pattern_ctors
              (br.br_indices
               @ List.concat_map
                   (fun entry -> Option.default [] entry.re_indices)
                   br.br_recursive))
      tm.tm_branches
  in
  let ctor_lines cname =
    ["inductive " ^ cname ^ ": " ^ Coq_erasure.ctor_inductive cname;
     "dependent " ^ cname ^ ": "
     ^ if Coq_erasure.dependent_ctor cname then "yes" else "no"]
  in
  let formals = Hhlib.take params_num (Coq_typing.get_type_args ind_ty) in
  let scope =
    match
      Coq_transl.optional_scope (List.rev formals) name
        (Coqterms.mk_vars formals)
    with
    | Ok () -> "scope: yes"
    | Error reason -> "scope: no (" ^ reason ^ ")"
  in
  let copy_lines = function
    | Some tm -> template_lines tm
    | None ->
       ["no template: "
        ^ match List.find_opt (fun c -> not (Defhash.mem c)) constrs with
          | Some c -> "missing constructor " ^ c
          | None -> "declaration-level subset"]
  in
  let estimate =
    "estimate: "
    ^ Coqterms.with_unique_ids_returned (fun () ->
        match Option.bind template (Coq_transl.generic_inverse name) with
        | Some inverse -> estimate_text inverse
        | None -> "no inverse")
  in
  ("spec_template " ^ name)
  :: copy_lines template
  @ ["refreshed"] @ copy_lines refreshed
  @ (match template with
     | Some tm ->
        List.concat_map ctor_lines
          (Hhlib.sort_uniq String.compare (template_ctors tm))
        @ [scope;
           "weaker guards: "
           ^ string_of_int (Coq_transl.weaker_guard_count tm)]
     | None -> [scope])
  @ [estimate]

(* Print the template of the inverse of the inductive [name0] (see
   [spec_template_lines]), with the translation state prepared as
   [hammer_transl] prepares it.  An error, such as a name that is no
   inductive, is printed as [Hammer_errors.try_cmd] prints it. *)
let hammer_spec_template name0 =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try_cmd (fun () ->
    try
      let name = prepare_declaration env sigma name0 in
      List.iter Msg.notice (spec_template_lines name)
    with Not_found ->
      Msg.error ("Not found: " ^ name0))

(* The name of the global [name0] in the translation, with the declarations
   of the environment in the translation state: where one of them is not
   there yet, they are all added again ([Coq_transl.reinit]), which drops
   the caches of the declarations; otherwise the state is left as it is, so
   that a cover asked for again comes from the cache.  So a cached cover
   outlives a change of the limits of [Hammer_spec_limits] or of a switch:
   the change takes effect for a family whose cover is cached once the
   caches of the declarations are cleared, by [Hammer_cleanup] or by the
   translation of a goal, which clears them.  [Not_found] when there is no
   such global. *)
let prepare_declarations env sigma name0 =
  let (name, defs) = global_declarations env sigma name0 in
  if List.exists (fun d -> not (Defhash.mem (Hh_term.get_hhdef_name d))) defs
  then
    Coq_transl.reinit defs;
  name

(* The lines of the diagnostic [Hammer_spec_cover] for the inductive [name]
   of the declarations ([Coq_transl.declaration_cover]): after the line
   "spec_cover <name>", the line "not eligible: <reason>", or the line
   "positions: <position>, ..." with what each informative index position
   is, then one line per leaf in ordinal order,

   leaf <n> [<target>; ...] <candidate> stop=<reason> emit=<emission>

   with the targets as [Spec_rules.string_of_pat] prints them and the
   candidate "root" for the root ([Spec_rules.is_root]), which has none,
   "unvisited" for the root where the work stopped before its visit, which
   is then the only leaf, and otherwise "survivors=<c>,... eliminated=<e>
   solved=<s> dependent=<yes|no> size=<z> clauses=<c>", "-" for no
   survivor and "unknown" for an unknown clause estimate, and the emission
   "yes" where the switch of the family's kind, Hammer
   PredicatePatternRules for a [Prop]-sorted family and Hammer
   DataPatternRules for a data family, states the leaf's rule, whether or
   not it is set, or "no:<why>" with the reason it does not
   ([Coq_transl.leaf_emission]), followed, for a
   leaf with a candidate, by the line "rule <formula>" with the
   candidate's rule, the formula that the axiom of an emitted rule states;
   then the line

   family size=<s>/<a> clauses=<c>/<b> work=<w>/<l> depth=<d> charging=<m>

   with the charge of the family against its allowances, "unknown" for an
   unknown clause allowance, the work spent against its limit, the depth
   limit and the charging mode, "conservative" or "emitted".  The cover is
   computed as part of the translation of [name], as [spec_template_lines]
   computes the template. *)
let spec_cover_lines name =
  let open Spec_rules in
  let (result, _) =
    Coq_transl.as_translation name (fun () ->
      Coq_transl.declaration_cover name)
  in
  let position = function
    | Coq_transl.Data_position -> "data"
    | Coq_transl.Type_index -> "type index"
    | Coq_transl.Not_stable -> "not stable"
  in
  let candidate lf =
    match lf.lf_visit with
    | None -> if is_root lf && lf.lf_visited then "root" else "unvisited"
    | Some v ->
       let c = v.vs_candidate in
       Printf.sprintf
         "survivors=%s eliminated=%d solved=%d dependent=%s size=%d \
          clauses=%s"
         (if c.cd_survivors = [] then "-"
          else String.concat "," c.cd_survivors)
         c.cd_eliminated c.cd_solved
         (if c.cd_dependent then "yes" else "no")
         v.vs_size
         (match v.vs_clauses with
          | Some n -> string_of_int n
          | None -> "unknown")
  in
  let leaf lf =
    Printf.sprintf "leaf %d [%s] %s stop=%s emit=%s" lf.lf_ordinal
      (String.concat "; " (List.map string_of_pat lf.lf_targets))
      (candidate lf) (string_of_stop lf.lf_stop)
      (match Coq_transl.leaf_emission lf with
       | Ok () -> "yes"
       | Error reason -> "no:" ^ reason)
    :: match lf.lf_visit with
       | Some v ->
          ["rule " ^ Coqterms.string_of_coqterm v.vs_candidate.cd_rule]
       | None -> []
  in
  ("spec_cover " ^ name)
  :: match result with
     | Error reason -> ["not eligible: " ^ reason]
     | Ok fc ->
        let cv = fc.Coq_transl.fc_cover in
        let lm = cv.cv_limits in
        ("positions: "
         ^ String.concat ", " (List.map position fc.Coq_transl.fc_positions))
        :: List.concat_map leaf cv.cv_leaves
        @ [Printf.sprintf
             "family size=%d/%d clauses=%d/%s work=%d/%d depth=%d \
              charging=%s"
             cv.cv_size lm.lm_size cv.cv_clauses
             (match lm.lm_clauses with
              | Some n -> string_of_int n
              | None -> "unknown")
             cv.cv_work lm.lm_work lm.lm_depth
             (if !Coq_transl_opts.opt_spec_charge_skipped = 1 then
                "conservative"
              else "emitted")]

(* Print the cover of the family [name0] (see [spec_cover_lines]), with the
   declarations prepared by [prepare_declarations], which keeps a cover
   that is cached under the limits and the switches it was computed under.
   A name that is no inductive of the declarations is not eligible; an
   error is printed as [Hammer_errors.try_cmd] prints it. *)
let hammer_spec_cover name0 =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try_cmd (fun () ->
    try
      let name = prepare_declarations env sigma name0 in
      List.iter Msg.notice (spec_cover_lines name)
    with Not_found ->
      Msg.error ("Not found: " ^ name0))

(* Set the bound [name] of the cover to [value]
   ([Coq_transl_opts.spec_limits]), and print every bound as "spec limits:
   <name>=<value> ...".  The bound holds for every cover computed after it
   is set, in the process: a cover cached before, which the caches of the
   declarations keep until they are cleared, keeps the bounds it was
   computed under, so the setting takes effect for its family once they
   are cleared, by [Hammer_cleanup] or by the translation of a goal.
   [Hammer_cleanup] leaves the bounds as they are.  An unknown name and a
   value out of the bound's range are errors, printed as
   [Hammer_errors.try_cmd] prints them, which leave the bounds as they
   are. *)
let hammer_spec_limits name value =
  let limits = Coq_transl_opts.spec_limits in
  try_cmd (fun () ->
    match List.assoc_opt name limits with
    | None ->
       raise (HammerError
                ("Hammer_spec_limits: unknown limit " ^ name ^ " (one of "
                 ^ String.concat ", " (List.map fst limits) ^ ")"))
    | Some (bound, largest) ->
       if value < 0 then
         raise (HammerError
                  (Printf.sprintf
                     "Hammer_spec_limits: the limit %s takes no negative \
                      value, not %d" name value));
       if value > largest then
         raise (HammerError
                  (Printf.sprintf
                     "Hammer_spec_limits: the limit %s is at most %d, not %d"
                     name largest value));
       bound := value;
       Msg.notice
         ("spec limits: "
          ^ String.concat " "
              (List.map
                 (fun (name, (bound, _)) ->
                    name ^ "=" ^ string_of_int !bound)
                 limits)))

(* Print "covers=<n> hyp_templates=<m>", the numbers of covers computed and
   of templates of local facts started since the last call
   ([Coq_transl.take_cover_count], [Coq_transl.take_hyp_template_count]),
   and set them to zero. *)
let hammer_spec_stats () =
  let covers = Coq_transl.take_cover_count () in
  let templates = Coq_transl.take_hyp_template_count () in
  Msg.notice
    ("covers=" ^ string_of_int covers ^ " hyp_templates="
     ^ string_of_int templates)

(* Report how many speculative schema-application candidates were rejected
   after having produced dependency or ownership effects, and how many such
   effects were discarded with them. *)
let hammer_speculation_stats () =
  let rejected, effects = Coq_transl.speculation_stats () in
  Msg.notice
    (Printf.sprintf "rejected_schema_candidates_with_effects=%d discarded_effects=%d"
       rejected effects)

(* Dump the complete axiom closure of one declaration without resetting the
   translation caches.  Unlike [hammer_dump], this diagnostic performs no
   premise selection; it is useful for checking that metadata replayed from a
   prior owner's structural cache hit is attached to the current owner alone. *)
let hammer_dump_transl name0 fname =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let glob = Utils.get_global name0 in
    let (_, def) = hhdef_of_global env sigma glob in
    let name = Hh_term.get_hhdef_name def in
    Coq_transl.reinit (get_defs env sigma);
    Coq_transl.retranslate [name];
    let oc = open_out (Opt.resolve_dump_path fname) in
    Fun.protect ~finally:(fun () -> close_out_noerr oc)
      begin fun () ->
        ignore
          (Tptp_out.write_fol_problem (output_string oc)
             (Coq_transl.get_axioms [name])
             ("_HAMMER_DIAGNOSTIC",
              Coqterms.Equal(Coqterms.Const "$True", Coqterms.Const "$True")));
        flush oc
      end
  with Not_found ->
    Msg.error ("Not found: " ^ name0)

let hammer_transl_tac () =
  try_goal_tactic
    begin fun gl ->
      let env = Proofview.Goal.env gl in
      let sigma = Proofview.Goal.sigma gl in
      let (goal, hyps, defs) = get_goal_context env sigma gl in
      let name = Hh_term.get_hhdef_name goal in
      Coq_transl.remove_def name;
      List.iter (fun d -> Coq_transl.remove_def (Hh_term.get_hhdef_name d)) hyps;
      Coq_transl.reinit (goal :: hyps @ defs);
      Coq_transl.register_hypotheses
        (List.rev_map Hh_term.get_hhdef_name hyps);
      List.iter
        begin fun (n, a) ->
          Msg.notice (n ^ ": " ^ Coqterms.string_of_coqterm a)
        end
        (Coq_transl.translate name);
      Tacticals.tclIDTAC
    end

(* Writes the ATP problem of the goal [gl] with [write] to the dump path
   [fname], with the premises [select goal hyps defs] picks from the
   accessible objects [defs].  The goal is left unchanged. *)
let dump_goal_problem gl fname select write =
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  let (goal, hyps, defs) = get_goal_context env sigma gl in
  write (Opt.resolve_dump_path fname) (select goal hyps defs) hyps defs goal

(* The problem "f.p" comes with its provenance sidecar "f.p.prov"
   (Provers.publish_atp). *)
let hammer_dump_tac fname =
  try_goal_tactic
    begin fun gl ->
      dump_goal_problem gl fname
        begin fun goal hyps defs ->
          let ctx = make_extraction_ctx hyps defs goal in
          Opt.with_temp_dir (fun () -> dump_deps ctx hyps goal)
        end
        (fun path ->
           Provers.publish_atp ~problem:path ~provenance:(path ^ ".prov") ~companions:[]);
      Tacticals.tclIDTAC
    end

let hammer_dump fname ~pstate =
  let proof = Declare.Proof.get pstate in
  let _, _, () = Proof.run_tactic (Global.env ()) (hammer_dump_tac fname) proof in
  ()

let hammer_features name =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let glob = Utils.get_global name in
    let (_, def) = hhdef_of_global env sigma glob in
    Msg.notice (Hhlib.sfold (fun x -> x) ", " (Features.get_def_features def))
  with Not_found ->
    Msg.error ("Not found: " ^ name)

let hammer_features_cached name =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let glob = Utils.get_global name in
    let (_, def) = hhdef_of_global env sigma glob in
    Msg.notice (Hhlib.sfold (fun x -> x) ", " (Features.get_def_features_cached def))
  with Not_found ->
    Msg.error ("Not found: " ^ name)

let hammer_objects () =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  Msg.info ("Found " ^ string_of_int (List.length (get_defs env sigma)) ^ " accessible Coq objects.")

let write_selection_metadata oc (metadata : Features.selection_metadata) =
  let string_of_occurrence = function
    | Some occurrence -> string_of_int occurrence
    | None -> "none"
  in
  Printf.fprintf oc "d_size=%d min_occ=%s median_occ=%s k=%d\n"
    metadata.def_candidates
    (string_of_occurrence metadata.seed_min_occ)
    (string_of_occurrence metadata.seed_median_occ)
    metadata.forced_slots

(* The readers of ATP output files, by the name of the prover whose format
   they read. *)
let atp_output_formats =
  [("vampire", Provers.extract_vampire_data); ("eprover", Provers.extract_eprover_data);
   ("z3", Provers.extract_z3_data); ("cvc4", Provers.extract_cvc4_data)]

(* What the fixed ATP output file [fname] in the format of the prover
   [format] says the proof used, with the status it reports.  The file must
   exist and report a status [Provers.read_status] accepts. *)
let read_atp_output format fname =
  let extract =
    match List.assoc_opt format atp_output_formats with
    | Some extract -> extract
    | None ->
       raise (HammerError ("Unknown ATP output format " ^ format ^ "; expected one of: " ^
                             String.concat ", " (List.map fst atp_output_formats) ^ "."))
  in
  if not (Sys.file_exists fname) then
    raise (HammerError ("ATP output file " ^ fname ^ " does not exist."));
  match Provers.read_status fname with
  | Some status -> extract status fname
  | None ->
     let accepted =
       List.map Atp_names.string_of_szs_status Atp_names.szs_success_statuses
     in
     raise (HammerError ("No accepted SZS status (" ^
                           String.concat " or " accepted ^ ") in " ^ fname ^ "."))

(* Reconstructs the current goal from the fixed ATP output file [fname] in
   the format of the prover [format], without running any prover: the
   prover-free diagnostic for replaying a pinned core.  It closes the goal or
   fails.  The test checkers read seven lines, each on its own and each
   beginning with its prefix, space included, followed by its items
   separated by single spaces (nothing follows the prefix when there is no
   item):
   - [hammer_replay: status <status>], once the file is read: the SZS status
     the file reports, [Theorem] or [ContradictoryAxioms];
   - [hammer_replay: cleared <id> ... <id>], before the tactics run: the
     hypotheses cleared;
   - [hammer_replay: inversions <ind> ... <ind>], before the tactics run: the
     inductive types the tactics are given as inversion hints, as Rocq
     prints them;
   - [hammer_replay: context <id> ... <id>], once the hypotheses are cleared
     and before the first batch: the named context of the goal the tactics
     run on, in context order; not printed when the clearing fails;
   - [hammer_replay: batches <n>], right after the context line: the number
     of numbered batches of the attempt, which run after the pretactics and
     are numbered 1 to <n>: the batches of [run_tactics], with the batch of
     DirectedInversion when there is one and with the legacy Reconstr batches
     when their tactics are loaded, the pretactics not counted;
   - [hammer_replay: batch <k>], on success: the winning batch, 0 being the
     pretactics;
   - [hammer_replay: tactic <tactic>], on success: the winning tactic with its
     arguments as [tactic_with_args] writes it, without [clear] and without a
     final period, so that it can follow the clearing of the cleared line in
     a proof script; a tactic of the batch of DirectedInversion includes the
     directed steps before it. *)
let hammer_replay_tac format fname =
  try_goal_tactic
    begin fun gl ->
      let info = read_atp_output format fname in
      let env = Proofview.Goal.env gl in
      let sigma = Proofview.Goal.sigma gl in
      let batch = ref 0 in
      let print_line prefix items =
        Msg.info ("hammer_replay: " ^ prefix ^ " " ^ String.concat " " items)
      in
      print_line "status" [Atp_names.string_of_szs_status info.Provers.status];
      reconstruct env sigma gl info
        ~on_start:begin fun args ->
          print_line "cleared" (List.map Id.to_string args.ra_clear);
          print_line "inversions" (List.map Utils.inductive_to_string args.ra_inverts)
        end
        ~on_cleared:(fun ids -> print_line "context" (List.map Id.to_string ids))
        ~on_batches:(fun n -> print_line "batches" [string_of_int n])
        ~on_success:begin fun args tac ->
          Msg.info ("hammer_replay: batch " ^ string_of_int !batch);
          Msg.info ("hammer_replay: tactic " ^ tactic_with_args sigma args tac)
        end
        ~on_failure:begin fun () ->
          Tacticals.tclZEROMSG (Pp.str ("hammer_replay: reconstruction from " ^ fname ^ " failed."))
        end
        ~on_batch:(fun k -> batch := k)
    end

(* Writes to the dump path [out] the problem that one minimization step
   ([Provers.minimize]) writes for the current goal when the ATP output is
   the fixed file [fname] in the format of the prover [format]: the
   hypotheses and the accessible objects the core names, chosen by the same
   selector and written by the same writer.  It runs no prover and leaves the
   goal unchanged. *)
let hammer_replay_min_tac format fname out =
  try_goal_tactic
    begin fun gl ->
      let info = read_atp_output format fname in
      dump_goal_problem gl out (fun _ _ defs -> Provers.get_atp_deps defs info)
        Provers.write_atp_file;
      Tacticals.tclIDTAC
    end

(* [f ()] under the options the evaluation hook fixes for its own work,
   whatever the file sets: Hammer Blacklist off and Hammer FilterProgram,
   FilterClasses and FilterHurkens on; gen-atp sets Hammer Predictions and
   Hammer PredictMethod for each cell inside [f].  The values these six
   options had before are restored when [f] returns or raises, so that the
   rest of the file sees the values it set. *)
let with_hook_options f =
  let blacklist = !Opt.search_blacklist
  and program = !Opt.filter_program
  and classes = !Opt.filter_classes
  and hurkens = !Opt.filter_hurkens
  and predictions = !Opt.predictions_num
  and predict_method = !Opt.predict_method in
  Fun.protect
    ~finally:begin fun () ->
      Opt.search_blacklist := blacklist;
      Opt.filter_program := program;
      Opt.filter_classes := classes;
      Opt.filter_hurkens := hurkens;
      Opt.predictions_num := predictions;
      Opt.predict_method := predict_method
    end
    begin fun () ->
      Opt.search_blacklist := false;
      Opt.filter_program := true;
      Opt.filter_classes := true;
      Opt.filter_hurkens := true;
      f ()
    end

(* The goal [gl], its hypotheses and the accessible definitions. *)
let hook_goal_context gl =
  get_goal_context (Proofview.Goal.env gl) (Proofview.Goal.sigma gl) gl

(* Writes [line] and a newline to the file [fname], replacing what it held:
   a result line of the hook, written directly, so that the name of a goal
   or the text of a tactic reaches the file as it is. *)
let write_hook_result fname line =
  Out_channel.with_open_text fname (fun oc -> output_string oc (line ^ "\n"))

(* The evaluation hook's action in the mode gen-atp on the goal [gl]: for
   each of [cells], in order, the problem atp/problems/<cell>/<name>.p with
   its provenance sidecar and its selection metadata. *)
let hook_gen_atp gl cells name =
  let (goal, hyps, defs) = hook_goal_context gl in
  let ctx = make_extraction_ctx hyps defs goal in
  List.iter
    begin fun ((met, n) as cell) ->
      let str = Hook_config.cell_name cell in
      Msg.info ("Parameters: " ^ str);
      Opt.predictions_num := n;
      Opt.predict_method := met;
      let dir = "atp/problems/" ^ str in
      ignore (Sys.command ("mkdir -p " ^ dir));
      (* Before the dump, not after: the metadata ranks the
         definitional candidates, and the dump releases the
         converted trees that ranking reads, so taking it second
         would convert every candidate whose size is not cached
         yet a second time. *)
      let metadata = Features.selection_metadata ctx n in
      let defs1 =
        Opt.with_temp_dir (fun () -> dump_deps ctx hyps goal)
      in
      let problem_base = dir ^ "/" ^ name in
      (* The metadata is a stable format for the
         premise-screening summarizer. Only accessible, nontrivial
         seed constants are counted; [none] denotes an empty seed,
         and an even seed uses its lower middle occurrence count
         as the median. Per-goal publication avoids append races
         under [make -j] and makes [.p] the marker for a complete
         [.p] with its [.prov] and [.meta]. *)
      Provers.publish_atp
        ~problem:(problem_base ^ ".p")
        ~provenance:(problem_base ^ ".prov")
        ~companions:[(problem_base ^ ".meta",
                      fun oc -> write_selection_metadata oc metadata)]
        defs1 hyps defs goal
    end
    cells;
  Msg.info ("Done processing " ^ name ^ ".\n");
  Tacticals.tclIDTAC

(* The evaluation hook's action in the mode reconstr on the goal [gl]: for
   each of [cells], from the last to the first, and each prover of
   [atp_output_formats], from the last to the first, a reconstruction from
   the ATP output atp/o/<prover>-<cell>/<name>.p, read in the prover's
   format, when the output reports a status [Provers.read_status] accepts
   and out/<prover>-<cell>/<name>.out, the result, does not exist yet.  Each
   attempt runs in a child process, which writes the result. *)
let hook_reconstr gl cells name =
  let rec hlp lst =
    match lst with
    | (cell, (prover, extract)) :: lst2 ->
       begin
         let str = prover ^ "-" ^ Hook_config.cell_name cell
         in
         let dir = "atp/o/" ^ str
         and odir = "out/" ^ str
         in
         let fname = dir ^ "/" ^ name ^ ".p"
         and ofname =  odir ^ "/" ^ name ^ ".out"
         in
         ignore (Sys.command ("mkdir -p " ^ odir));
         match Provers.read_status fname with
         | Some status when not (Sys.file_exists ofname) ->
           let pid = Unix.fork () in
           if pid = 0 then
             begin
               let env = Proofview.Goal.env gl in
               let sigma = Proofview.Goal.sigma gl in
               try
                 try_fun
                   begin fun () ->
                     Msg.info ("Reconstructing theorem " ^ name ^ " (" ^ str ^ ")...");
                     let info = extract status fname in
                     reconstruct env sigma gl info
                       ~on_start:(fun _ -> ())
                       ~on_cleared:ignore
                       ~on_batches:ignore
                       ~on_success:begin fun _ tac ->
                         let msg = "Success " ^ name ^ " " ^ str ^ " " ^ tac in
                         write_hook_result ofname msg;
                         Msg.info msg;
                         Unix._exit 0
                       end
                       ~on_failure:begin fun () ->
                         let msg = "Failure " ^ name ^ " " ^ str in
                         write_hook_result ofname msg;
                         Msg.info msg;
                         Unix._exit 1
                       end
                       ~on_batch:(fun _ -> ())
                   end
                   (fun p -> Feedback.msg_notice p; Unix._exit 1)
               with _ ->
                 Unix._exit 1
             end
           else
             begin
               ignore (Unix.waitpid [] pid);
               hlp lst2
             end
         | _ ->
           hlp lst2
       end
    | [] ->
       Tacticals.tclIDTAC
  in
  hlp (Hhlib.mk_all_pairs cells atp_output_formats)

(* The evaluation hook's action in the mode prove: a proof attempt with
   [Tactics.fcrush] in a child process, which writes its result to
   out/<name>.out unless that file exists. *)
let hook_prove name =
  let odir = "out/" in
  let ofname =  odir ^ "/" ^ name ^ ".out" in
  ignore (Sys.command ("mkdir -p " ^ odir));
  if not (Sys.file_exists ofname) then
    let pid = Unix.fork () in
    if pid = 0 then
      try
        write_hook_result ofname ("Failure " ^ name);
        try_fun
          begin fun () ->
            Msg.info ("Proving theorem " ^ name ^ "...");
            Proofview.tclORELSE
              (Proofview.tclBIND
                 (ltac_timeout !Opt.reconstr_timelimit "Tactics.fcrush" [])
                 (fun _ ->
                   let msg = "Success " ^ name in
                   write_hook_result ofname msg;
                   Msg.info msg;
                   Unix._exit 0))
              begin fun _ ->
                let msg = "Failure " ^ name in
                write_hook_result ofname msg;
                Msg.info msg;
                Unix._exit 1
              end
          end
          (fun p -> Feedback.msg_notice p; Unix._exit 1)
      with _ ->
        Unix._exit 1
    else
      begin
        ignore (Unix.waitpid [] pid);
        Tacticals.tclIDTAC
      end
  else
    Tacticals.tclIDTAC

(* The evaluation hook's action in the mode census on the goal [gl]: the
   file census/<name>.tsv, holding the header of [Goal_census] and the row of
   the goal, with [Defhash] populated as for the problems of gen-atp and
   nothing selected.  The counts are read from the declarations as they
   are; the second set from their translation with the pattern rules and
   the local facts switched on ([Goal_census.census]), which leaves the
   switches, the translation state and the decision log as a problem of
   gen-atp after it expects them.  The file replaces an earlier one of that
   name, as a problem of gen-atp does.  A goal whose census cannot be
   computed at all, because the goal or its context cannot be read, gets
   the row of [Goal_census.failed] and [Goal_census.spec_failed]. *)
let hook_census gl name =
  let (counts, spec) =
    try
      let (goal, hyps, defs) = hook_goal_context gl in
      Goal_census.census (goal :: hyps @ defs) (Hh_term.get_hhdef_name goal)
        (List.map Hh_term.get_hhdef_name hyps)
    with
    | Sys.Break as e -> raise e
    | _ -> (Goal_census.failed, Goal_census.spec_failed ())
  in
  ignore (Sys.command "mkdir -p census");
  let fname = "census/" ^ name ^ ".tsv" in
  let tmp = fname ^ ".tmp" ^ string_of_int (Unix.getpid ()) in
  Out_channel.with_open_text tmp
    (fun oc ->
       output_string oc
         (Goal_census.header ^ "\n"
          ^ Goal_census.row name counts spec ^ "\n"));
  Sys.rename tmp fname;
  Tacticals.tclIDTAC

(* [f ()], or, when it raises [Sys_error], a warning and no change: the hook
   carries on past a file it cannot read or write. *)
let hook_warn_on_sys_error f =
  try
    f ()
  with Sys_error s ->
    Msg.notice ("Warning: " ^ s);
    Tacticals.tclIDTAC

(* The evaluation hook's action in [mode] on each goal.  An error the action
   raises is reported and leaves the goal unchanged. *)
let hook_action mode cells name =
  try_goal_tactic_nofail begin fun gl ->
    hook_warn_on_sys_error begin fun () ->
      match mode with
      | Hook_config.Check -> Tacticals.tclIDTAC
      | Hook_config.Gen_atp -> with_hook_options (fun () -> hook_gen_atp gl cells name)
      | Hook_config.Reconstr -> hook_reconstr gl cells name
      | Hook_config.Prove -> hook_prove name
      | Hook_config.Census -> with_hook_options (fun () -> hook_census gl name)
    end
  end

exception Hook_rollback

(* Runs [tac] on what [Tactics.intros] leaves of the focused goals, then
   restores the proof state as it was before [intros]: the goals, their
   names and the existential variables.  What [tac] does outside the proof
   state, such as writing files or printing, stays.  The branch always ends
   with [Hook_rollback], whose failure restores the state; a failure of
   [intros] or of [tac] itself is passed on. *)
let rolled_back_after_intros tac =
  Proofview.tclORELSE
    (Proofview.tclTHEN
       (Proofview.tclONCE (Proofview.tclTHEN Tactics.intros tac))
       (Proofview.tclZERO Hook_rollback))
    begin function
      | (Hook_rollback, _) -> Proofview.tclUNIT ()
      | (e, info) -> Proofview.tclZERO ~info e
    end

(* The evaluation hook.  At every call it reads its mode from the first line
   of coqhammer.opt in the current directory ([Hook_config.parse_mode_line])
   and its cells from the environment ([Hook_config.parse_cells]); a line or
   a value they reject fails the call.  In the introduced mode the action
   runs on the goal after [intros], whose fresh names depend on the goal, its
   context, the global environment up to the hook and options such as
   Mangle Names, so that a problem generated in that mode and the replay of
   an output for it see the same names of hypotheses when both runs compile
   the same files with the same preamble; the goal is then restored, so that
   the proof script after the hook sees the goal it would see without the
   hook. *)
let hammer_hook_tac prefix name =
  try_goal_tactic_nofail begin fun gl ->
    Msg.info ("Processing theorem " ^ name ^ "...");
    hook_warn_on_sys_error begin fun () ->
      if check_goal_prop gl then
        let line =
          In_channel.with_open_text "coqhammer.opt"
            (fun ic -> Option.default "" (In_channel.input_line ic))
        in
        try_tactic
          begin fun () ->
            let config = Hook_config.parse_mode_line line in
            let cells = Hook_config.parse_cells (Sys.getenv_opt Hook_config.cells_variable) in
            let action = hook_action config.Hook_config.mode cells name in
            if config.Hook_config.introduced then rolled_back_after_intros action else action
          end
      else
        begin
          Msg.info "Goal not a proposition.\n";
          Tacticals.tclIDTAC
        end
    end
  end
