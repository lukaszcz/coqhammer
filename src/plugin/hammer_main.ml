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

let hhterm_of_global glob = mk_id (Utils.get_global_name glob)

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

(* A primitive array literal as a convertible term over the constants of its
   lemmas, which the library declares next to the type of arrays: [make] with
   the default, then [set] for each element that differs from it. *)
let array_term u elems default ty =
  let env = Global.env () in
  let array = Option.get (Environ.retroknowledge env).retro_array in
  let app name prim args =
    let c = Constant.change_label array (Id.of_string name) in
    match Environ.lookup_constant_opt c env with
    | Some { const_body = Primitive p; _ } when p = prim ->
       mkApp (mkConstU (c, u), args)
    | _ ->
       raise (HammerError ("Primitive arrays not supported: " ^
                             Constant.to_string c ^ " is not the primitive " ^
                               CPrimitives.to_string prim ^ "."))
  in
  let int i = mkInt (Uint63.of_int i) in
  let set (i, t) x =
    (i + 1, if Constr.equal x default then t else app "set" Arrayset [| ty; t; int i; x |])
  in
  let make = app "make" Arraymake [| ty; int (Array.length elems); default |] in
  snd (Array.fold_left set (0, make) elems)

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
  | Int _ | Float _ | String _ ->
     tuple [mk_id "$Literal"; mk_id (Option.get (Coq_convert.literal_name t))]
  | Array (u, elems, default, ty) -> hhterm_of (array_term u elems default ty)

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
  with e when recoverable e -> t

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

(* A value that cannot be read, such as an array that [array_term] refuses, is
   treated as that of an axiom. *)
let hhvalue_of env sigma b =
  try hhterm_of (without_projections env sigma b)
  with e when recoverable e -> mk_id "$Axiom"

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
     else hhvalue_of env sigma b
  | None -> mk_id "$Axiom"
  | exception Not_found -> mk_id "$Axiom"
  end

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
    | Names.GlobRef.IndRef i ->
       Hh_term.delay_hhterm
         (fun () ->
           let mip = snd (Inductive.lookup_mind_specif env i) in
           hhterm_of (without_projections env sigma
                        (Term.mkArity (mip.mind_arity_ctxt, mip.mind_sort))))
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
    term))

let hhdef_of_hyp env sigma (id, maybe_body, ty) =
  let kind = get_type_of env sigma ty in
  let body =
    match maybe_body with
    | Some b -> Hh_term.delay_hhterm (fun () -> hhvalue_of env sigma b)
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
   body)

let hhdef_of_goal env sigma concl =
  (mk_comb(mk_id "$Const", mk_id "_HAMMER_GOAL"),
   true,
   mk_comb(mk_id "$Sort", mk_id "$Prop"),
   Hh_term.delay_hhterm (fun () ->
     hhterm_of (without_projections env sigma
                  (EConstr.to_constr ~abort_on_undefined_evars:false sigma concl))),
   Hh_term.delay_hhterm (fun () -> mk_comb(mk_id "$Const", mk_id "_HAMMER_GOAL")))

let decls_of gl ids =
  List.filter (fun decl -> Id.Set.mem (Named.Declaration.get_id decl) ids)
    (Proofview.Goal.hyps gl)

(* The names of the hypotheses in [ids], in the order of the goal *)
let names_of_hyps gl ids =
  String.concat ", "
    (List.rev_map (fun decl -> Id.to_string (Named.Declaration.get_id decl)) (decls_of gl ids))

let readable (_, _, _, ty, _) =
  try ignore (Hh_term.force_hhterm ty); true
  with e when recoverable e -> false

let quantified_goal env sigma hyps siblings concl =
  hhdef_of_goal env sigma (Evar_goal.quantify env sigma hyps siblings concl)

let readable_sibling env sigma ty =
  readable (quantified_goal env sigma [] [ty] EConstr.mkProp)

(* The hypotheses whose type can be read, unlike that of one with an array that
   [array_term] refuses: the names of those that mention an existential variable,
   and the others.  The rest is reported, with the [siblings] that cannot be
   read. *)
let read_hyps siblings env sigma gl =
  let open Context.Named.Declaration in
  let hyps = Proofview.Goal.hyps gl in
  let to_constr = EConstr.to_constr sigma in
  let read decl =
    match
      hhdef_of_hyp env sigma
        (get_id decl, Option.map to_constr (get_value decl), to_constr (get_type decl))
    with
    | def when readable def -> Either.Left def
    | _ -> Either.Right (get_id decl)
    | exception e when recoverable e -> Either.Right (get_id decl)
  in
  let evar_ids = Evar_goal.evar_hyps env sigma hyps in
  (* what depends on a hypothesis that cannot be read is left out with it *)
  let read_evar_hyp decl unread =
    if Id.Set.disjoint unread (Termops.global_vars_set_of_decl env sigma decl) &&
       readable (quantified_goal env sigma [decl] [] EConstr.mkProp)
    then unread
    else Id.Set.add (get_id decl) unread
  in
  let unread_evar_hyps =
    List.fold_right read_evar_hyp (decls_of gl evar_ids) Id.Set.empty
  in
  let others = List.filter (fun decl -> not (Id.Set.mem (get_id decl) evar_ids)) hyps in
  let (defs, unread) = List.partition_map read others in
  let ignoring what names =
    if names <> "" then
      Msg.info ("Ignoring the " ^ what ^ " that cannot be translated: " ^ names)
  in
  ignoring "hypotheses"
    (names_of_hyps gl (List.fold_right Id.Set.add unread unread_evar_hyps));
  ignoring "other goals"
    (String.concat ", "
       (List.filter_map
          (fun ty ->
             if readable_sibling env sigma ty then None
             else Some (Pp.string_of_ppcmds (Printer.pr_leconstr_env env sigma ty)))
          siblings));
  (Id.Set.diff evar_ids unread_evar_hyps, defs)

(* The goal with the hypotheses [evar_ids], which mention existential variables,
   as premises, and the [siblings], other goals to prove with it. *)
let goal_with evar_ids siblings env sigma gl =
  let concl = Proofview.Goal.concl gl in
  if Id.Set.is_empty evar_ids && not (Termops.occur_existential sigma concl) then
    hhdef_of_goal env sigma concl
  else
    quantified_goal env sigma (decls_of gl evar_ids)
      (List.filter (readable_sibling env sigma) siblings) concl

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
      catch_errors
        (fun () ->
           ignore (Typeops.type_of_global_in_context env glob_ref); true)
        (fun _ -> false)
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
                  (List.filter_map
                     (fun r ->
                        try Some (hhdef_of_global env sigma r)
                        with e when recoverable e -> None)
                     (my_search env)))

let linked_hyps env sigma gl =
  Evar_goal.linked_hyps env sigma (Proofview.Goal.hyps gl) (Proofview.Goal.concl gl)

(* The three views of a goal every entry point below starts from.  Building the
   selection context from them is left to the caller: it reads the filtering
   options, so some entry points must set those first. *)
let get_goal_context env sigma gl =
  let (readable, hyps) = read_hyps [] env sigma gl in
  let evar_ids = Id.Set.inter (linked_hyps env sigma gl) readable in
  (goal_with evar_ids [] env sigma gl, hyps, get_defs env sigma)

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
    with e when recoverable e ->
      raise (HammerError ("Lemma " ^ Utils.constr_to_string sigma c ^
                            " cannot be used: " ^ Pp.string_of_ppcmds (CErrors.print e)))
  in
  List.map snd (unique_hhdefs (List.map get_lemma l))

let ltac_timeout tm tac (args: Tacinterp.Value.t list) =
  Hhpartac.ptimeout tm (Utils.ltac_eval tac args)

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

(* Whether [s] names a hypothesis of the goal; looked up in the named
   context, since in Nametab a global of the same name shadows it. *)
let is_hyp_name env s =
  Id.is_valid s && Environ.mem_named (Id.of_string s) env

(* [hints] extended by Atp_names.inversion_hints with the mutual blocks of
   the families of the local facts of [info], read from the kernel. *)
let block_hints info hints =
  let block s =
    try Coq_erasure.mutual_block s with Not_found | Failure _ -> []
  in
  Atp_names.inversion_hints ~block info.Provers.hinvs hints

let get_tac_args env info =
  let is_hyp = is_hyp_name env in
  (* A hypothesis name is local only: neither resolved as a global nor
     unfolded.  So a local definition the core unfolds but does not list as a
     dependency is kept only through the owners, with OwnerRetention on. *)
  let (local_deps, deps) = List.partition is_hyp info.Provers.deps in
  let defs = List.filter (fun s -> not (is_hyp s)) info.Provers.defs in
  let owners =
    if !Opt.owner_retention then List.filter is_hyp info.Provers.owners else []
  in
  let inverts =
    block_hints info
      (Hhlib.sort_uniq Stdlib.compare
         (info.Provers.inversions @ info.Provers.cases))
  in
  let locate s =
    try
      Utils.get_global s
    with Not_found ->
      Names.GlobRef.VarRef(Id.of_string s)
  in
  let filter_nonvars =
    List.filter (fun r -> match r with Names.GlobRef.VarRef(_) -> false | _ -> true)
  in
  let filter_consts =
    List.filter (fun r -> match r with Names.GlobRef.ConstRef(_) -> true | _ -> false)
  in
  let locate_inductive s =
    match locate s with
    | Names.GlobRef.IndRef(i) -> i
    | _ -> raise (HammerError ("ATP premise " ^ s ^ " is not an inductive type."))
  in
  (List.map globref_to_econstr (filter_nonvars (List.map locate deps)),
   List.map globref_to_const (filter_consts (List.map locate defs)),
   List.map locate_inductive inverts,
   List.map Id.of_string (local_deps @ owners))

(* The local hypotheses not needed by the ATP proof: neither used as
   premises (`used_ids`), nor put in the goal for their existential
   variables (`evar_ids`), nor depended upon by one of these, by the goal
   or by the `siblings` proved with it. Clearing them before
   reconstruction considerably speeds up proof search (issue #118).
   Section variables are never cleared. *)
let hyps_to_clear env sigma gl evar_ids siblings used_ids =
  if not !Opt.clear_unused then
    []
  else
    let keep =
      Evar_goal.needed_hyps env sigma (List.fold_right Id.Set.add used_ids evar_ids)
        (Proofview.Goal.concl gl :: siblings)
    in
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

(***************************************************************************************)

(* Stops the batch of provers whose proofs a hammer call reconstructs. *)
let stop_open_batch = ref (fun () -> ())

(* The first success of [tac ()], running [finally] however [tac] ends: also with
   an interrupt, an exception that the tactic monad does not catch and that may
   arrive in any tactic run.  Such an exception, or an assertion of Rocq that
   fails, also leaves a forked worker through here, where [finally] would stop the
   provers of the parent.  As in [Proofview.tclTIMEOUT], the lifted unit makes
   [tac] run inside the handler. *)
let protect finally tac =
  let open Logic_monad in
  let open BackState in
  let pid = Unix.getpid () in
  let finally () = if Unix.getpid () = pid then finally () in
  let tac =
    lift (NonLogical.return ()) >>= fun () -> Proofview.UnsafeRepr.repr (tac ())
  in
  let run state () =
    match NonLogical.run (BackState.repr (BackState.run tac state)) with
    | result -> finally (); result
    | exception e ->
       let e = Exninfo.capture e in
       finally ();
       Exninfo.iraise e
  in
  Proofview.UnsafeRepr.make
    (get >>= fun state ->
     lift (NonLogical.make (run state)) >>= function
     | Nil e -> zero e
     | Cons ((result, state), _) -> set state >> return result)

let closing_batch tac = protect (fun () -> !stop_open_batch ()) tac

(* [tac ()] with one ATP proof to reconstruct, which the provers have to find in
   the time of a reconstruction batch *)
let quickly tac =
  let atp_limit = !Opt.atp_timelimit and retries = !Opt.reconstr_retries in
  let limit = if !Opt.reconstr_timelimit = 0 then atp_limit else !Opt.reconstr_timelimit in
  protect
    (fun () -> Opt.atp_timelimit := atp_limit; Opt.reconstr_retries := retries)
    begin fun () ->
      Opt.atp_timelimit := min atp_limit limit;
      Opt.reconstr_retries := 0;
      tac ()
    end

(* Whether the reconstruction of the goal of [gl] may need dependent elimination
   ("dep: on"), given the inductive types inverted in the ATP proof.  Plain
   inversion does not suffice for:
   - an element of an inverted indexed family that the rest of the goal
     mentions, unless its indices are variables that can be generalized;
   - an inverted hypothesis or an equation whose inversion equates dependent
     pairs: an index has a type that depends on another index, or is built by a
     constructor with a dependent field;
   - a proof of [x = x] that the rest of the goal mentions. *)
let needs_dep_elim gl inverts =
  let open EConstr in
  let module R = Context.Rel.Declaration in
  let evd = Proofview.Goal.sigma gl in
  (* the hypotheses and the premises of the goal, the innermost first *)
  let (ctx, concl) =
    decompose_prod_decls evd
      (it_mkNamedProd_or_LetIn evd (Proofview.Goal.concl gl) (Proofview.Goal.hyps gl))
  in
  let env = push_rel_context ctx (Proofview.Goal.env gl) in
  (* does one of the last [n] arguments of [t] have a type, not a proposition,
     that depends on another one of them? *)
  let dependent_args n t =
    let (args, _) =
      Reductionops.whd_decompose_prod_decls env evd (Retyping.get_type_of env evd t)
    in
    let rec dependent = function
      | [] -> false
      | (k, d, before) :: rest ->
        (List.exists (fun i -> not (Vars.noccurn evd i (R.get_type d))) (List.init k succ) &&
         not (UnivGen.QualityOrSet.is_prop
                (Retyping.get_sort_quality_of (push_rel_context before env) evd
                   (R.get_type d)))) ||
        dependent rest
    in
    dependent (List.init n (fun j -> (n - j - 1, List.nth args j, List.skipn (j + 1) args)))
  in
  let rec equates_pairs t =
    let (head, args) = decompose_app_list evd t in
    match kind evd head with
    | Constr.Construct ((ind, _ as c), _) ->
      dependent_args (Inductiveops.constructor_nrealdecls env c) head ||
      (* a constructor may be applied to fewer arguments than its parameters *)
      List.exists equates_pairs (Hhlib.drop (Inductiveops.inductive_nparams env ind) args)
    | _ -> false
  in
  let mentioned i =
    not (Vars.noccurn evd i concl) ||
    List.exists (fun j -> not (Vars.noccurn evd (i - j - 1) (R.get_type (List.nth ctx j))))
      (List.init (i - 1) Fun.id)
  in
  (* the hypotheses of an indexed family: the de Bruijn index, the family, and
     its parameters and indices.  The types are reduced without the matches and
     the fixpoints, which may compute for an unbounded time. *)
  let elements =
    List.concat
      (List.mapi
         (fun j d ->
            let ty =
              Reductionops.whd_betadeltazeta env evd (Vars.lift (j + 1) (R.get_type d))
            in
            let (head, args) = decompose_app_list evd ty in
            match kind evd head with
            | Constr.Ind (ind, _) when Inductiveops.inductive_nrealargs env ind > 0 ->
              [ (j + 1, head, ind, List.chop (Inductiveops.inductive_nparams env ind) args) ]
            | _ -> [])
         ctx)
  in
  let is_eq ind = Names.Ind.CanOrd.equal ind (Utils.get_inductive "Init.Logic.eq") in
  let (equations, elements) = List.partition (fun (_, _, ind, _) -> is_eq ind) elements in
  let elements =
    List.filter (fun (_, _, ind, _) -> List.exists (Names.Ind.CanOrd.equal ind) inverts) elements
  in
  let generalizes i (params, indices) =
    let rec distinct_vars = function
      | [] -> true
      | t :: ts ->
        isRel evd t && not (List.exists (eq_constr evd t) ts) && distinct_vars ts
    in
    distinct_vars indices &&
    not (List.exists
           (fun t ->
              let v = destRel evd t in
              List.exists (fun p -> not (Vars.noccurn evd v p)) params ||
              List.exists
                (fun (j, _, _, (_, indices)) ->
                   j <> i && mentioned j &&
                   List.exists (fun u -> not (Vars.noccurn evd v u)) indices)
                elements)
           indices)
  in
  let needs_element (i, head, ind, (_, indices as args)) =
    not (generalizes i args) &&
    (mentioned i ||
     List.exists equates_pairs indices ||
     dependent_args (Inductiveops.inductive_nrealdecls env ind) head)
  in
  let needs_equation (i, _, _, (params, indices)) =
    match List.skipn 1 params, indices with
    | [ x ], [ y ] ->
      (eq_constr evd x y && mentioned i) || (equates_pairs x && equates_pairs y)
    | _ -> false
  in
  List.exists needs_element elements || List.exists needs_equation equations

(* Reconstruction goes by stages, the numbers of the batches of tactics from 0;
   stage 0 also tries the pretactics.  Runs one of them, and when it fails
   calls [msg_fail] with whether there is a next one. *)
let run_tactics stage clear_ids deps defs inverts msg_success msg_fail msg_batch =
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
  and rsauto =
    usolve (use_deps <*> sauto (mkopts (default_s_opts ())))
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
  let dep_batch =
    [ (rhdauto_lq_dep, "hauto lq: on dep: on");
      (rhauto_dep, "hauto dep: on");
      (rsdauto_lq_dep, "sauto lq: on dep: on");
      (rsauto_dep, "sauto dep: on") ]
  in
  (* The first batch runs next to the provers and proves most of what can be
     proved.  The later ones are wider: the time they take is mostly that of
     the ATP proofs which no tactic reconstructs, and those cost the time limit
     once per batch.  The second has what differs most from the first: no
     directed rewriting, which gets in the way with a premise [v = c (f v)],
     and [sauto] with its own defaults.  The dep: on tactics may introduce UIP,
     so they come last unless the goal may need them. *)
  let tactics needs_dep =
    let first =
      [ (rhauto, "hauto");
        (rqauto, "qauto");
        (rhfcrush, "hfcrush");
        (rhlqauto, "hauto lq: on") ]
    and second =
      [ (rsauto, "sauto");
        (rhauto_nodrew, "hauto drew: off");
        (rhfcrush_nodrew, "hfcrush drew: off");
        (rhauto_l_nodrew, "hauto l: on drew: off");
        (rhauto_lq_nodrew, "hauto lq: on drew: off");
        (rlqdauto4_nodrew, "qauto depth: 4 l: on drew: off");
        (rhdauto6_lq_nodrew, "hauto depth: 6 lq: on drew: off");
        (rhbauto_nodrew, "hauto brefl: on drew: off") ]
    and others =
      [ [ (rhcrush, "hcrush");
          (rhbauto, "hauto brefl: on");
          (rhecrush, "hecrush");
          (rhdauto6_lq, "hauto depth: 6 lq: on");
          (rlqdauto4, "qauto depth: 4 l: on");
          (rqblast, "qblast");
          (rlhauto, "hauto l: on");
          (rhdauto4, "hauto depth: 4") ];
        [ (rhbauto_lq, "hauto brefl: on lq: on");
          (rhbfcrush, "hfcrush brefl: on");
          (rheauto, "hauto depth: 2 lq: on exh: on");
          (rhbauto4000, "hauto limit: 4000 brefl: on");
          (rhauto_norew, "hauto rew: off");
          (rhauto_lq_norew, "hauto lq: on rew: off");
          (rhbauto_lq_nodrew, "hauto brefl: on lq: on drew: off");
          (rhbfcrush_nodrew, "hfcrush brefl: on drew: off");
          (rhbauto_norew, "hauto brefl: on rew: off") ] ]
    in
    if needs_dep then
      first :: second :: dep_batch :: others
    else
      first :: second :: others @ [ dep_batch ]
  in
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
  let batches needs_dep = tactics needs_dep @ legacy in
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
  let fail () = Tacticals.tclZEROMSG (Pp.str "The reconstruction batch failed.") in
  (* When the clearing or the batch fails, [msg_fail] runs on the goal as it was
     before clearing. *)
  Proofview.tclORELSE
    ((if clear_ids = [] then Tacticals.tclIDTAC else Tactics.clear clear_ids) >>= fun () ->
     Proofview.Goal.enter begin fun gl ->
       let run_batch () =
         let needs_dep = not !avoid_uip && needs_dep_elim gl inverts in
         msg_batch (stage + 1);
         run !Opt.reconstr_timelimit (List.nth (batches needs_dep) stage) msg_success fail
       in
       if stage = 0 then run 1 pretactics msg_success run_batch else run_batch ()
     end)
    (fun _ -> try_tactic (fun () -> msg_fail (stage + 1 < List.length (batches false))))

(* Reports the prover that succeeded and what it used.  Both prover paths end
   here so that the message, the minimization and the dependency listing stay
   in step; the greedy schedule reports from the parent, for a proof about to
   be reconstructed, rather than from each child that happened to finish. *)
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
          block_hints info info.Provers.inversions }
  in
  if msg <> "" then
    Msg.info msg;
  info

(* The ATP proofs of a batch of provers, each with the slot of the job that
   found it.  [next] waits for the next proof within the batch's time limit,
   [ready] returns those that have already arrived, [slots] returns the slots
   that are done (they returned a proof or reported a failure) and the others,
   and [stop] stops the jobs still running.  The jobs keep running while a
   proof is reconstructed and are not suspended, since each prover's time
   limit is measured by the clock. *)
type gs_batch = {
  next : unit -> (int * string * Provers.atp_info) option;
  ready : unit -> (int * string * Provers.atp_info) list;
  slots : unit -> int list * int list;
  stop : unit -> unit;
}

let atp_failure () =
  raise (HammerFailure "ATPs failed to find a proof.\nYou may try increasing the ATP time limit with 'Set Hammer ATPLimit N' (default: 20s).")

(* Starts the jobs of the first [!Opt.gs_mode] elements of [seq], each
   invoking one ATP on the premises returned by its selection function.  Each
   element of [seq] is: (index, (prover description, prover, selection
   function)). *)
let run_gs_provers hyps deps goal clean seq =
  match Hhlib.take !Opt.gs_mode seq with
  | [] -> clean (); atp_failure ()
  | enabled_seq ->
     let failed = ref [] in
     let report_failed idx =
       if not (List.mem idx !failed) then
         failed := idx :: !failed
     in
     let jobs =
       List.map
         begin fun (idx, (pname, prover, select)) progress ->
           try
             let deps1 = select () in
             (* All hypotheses are always passed to the ATPs (only deps
                are subject to premise selection) *)
             (* The schedule's own label names the premise selection this
                slot used, which the prover itself knows nothing about. *)
             let (_, info) = Provers.predict ~only:prover deps1 hyps deps goal in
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
     let batch = Parallel.create report_failed time in
     stop_open_batch := (fun () -> Parallel.stop batch);
     (try Parallel.start batch jobs with e -> clean (); raise e);
     let arrived = ref [] in
     let note ((idx, _, _) as proof) =
       arrived := idx :: !arrived;
       proof
     in
     { next = (fun () -> Option.map note (Parallel.next batch));
       ready = (fun () -> List.map note (Parallel.ready batch));
       slots =
         begin fun () ->
           let finished = !arrived @ !failed in
           (finished,
            List.filter
              (fun idx -> not (List.mem idx finished))
              (List.map fst enabled_seq))
         end;
       stop = (fun () -> Parallel.stop batch; clean ()) }

(* Each prover of the schedules with the name the schedules report it by *)
let cvc5 = ("CVC5", Provers.cvc5)
let cvc5max = ("CVC5 max-triggers", Provers.cvc5max)
let vampire = ("Vampire", Provers.vampire)
let eprover = ("Eprover", Provers.eprover)
let z3 = ("Z3", Provers.z3)

(* All (prover, premise) combinations in the greedy order of the cvc5
   evaluation, so that the available provers take the slots of missing ones;
   GSMode and ReconstrRetries bound how many of them run. *)
let greedy_predictor_sequence =
  List.map
    (fun (prover, pred_method, preds_num) -> (prover, (pred_method, preds_num)))
    [(cvc5max, "knn", 128);
     (cvc5, "knn", 256);
     (cvc5, "knn", 64);
     (vampire, "nbayes", 256);
     (cvc5max, "knn", 32);
     (vampire, "nbayes", 1024);
     (cvc5, "nbayes", 128);
     (cvc5max, "knn", 64);
     (cvc5, "knn", 1024);
     (cvc5max, "knn", 256);
     (vampire, "nbayes", 128);
     (cvc5, "nbayes", 256);
     (cvc5, "nbayes", 64);
     (vampire, "knn", 128);
     (vampire, "knn", 1024);
     (cvc5, "knn", 128);
     (cvc5, "nbayes", 32);
     (eprover, "knn", 32);
     (cvc5max, "nbayes", 128);
     (vampire, "knn", 256);
     (vampire, "nbayes", 64);
     (eprover, "knn", 1024);
     (z3, "nbayes", 128);
     (cvc5max, "nbayes", 64);
     (vampire, "knn", 32);
     (cvc5max, "nbayes", 32);
     (cvc5, "nbayes", 1024);
     (eprover, "knn", 64);
     (eprover, "knn", 128);
     (eprover, "nbayes", 1024);
     (cvc5max, "nbayes", 256);
     (vampire, "knn", 64);
     (cvc5, "knn", 32);
     (vampire, "nbayes", 32);
     (cvc5max, "nbayes", 1024);
     (cvc5max, "knn", 1024);
     (eprover, "nbayes", 64);
     (eprover, "nbayes", 32);
     (z3, "knn", 32);
     (eprover, "nbayes", 128);
     (z3, "knn", 64);
     (z3, "nbayes", 32);
     (z3, "nbayes", 64);
     (z3, "knn", 128);
     (eprover, "nbayes", 256);
     (eprover, "knn", 256);
     (z3, "knn", 256);
     (z3, "nbayes", 256);
     (z3, "nbayes", 1024);
     (z3, "knn", 1024)]

let choice_prover_sequence =
  List.map (fun prover -> (prover, ())) [cvc5; vampire; eprover; z3]

(* The slots of a schedule with an enabled prover, except those in [tried],
   each with its index in the schedule. *)
let remaining_slots schedule tried =
  List.filter
    (fun (idx, ((_, prover), _)) ->
       Provers.prover_enabled prover && not (List.mem idx tried))
    (List.mapi (fun idx slot -> (idx, slot)) schedule)

let greedy_selected_deps ctx pred_method preds_num fname =
  let predicted = Features.run_predict ctx fname preds_num pred_method in
  Features.merge_def_slots ctx preds_num predicted

let dump_deps ctx hyps goal =
  (* Dumping is parameterized by [Opt.predict_method] and
     [Opt.predictions_num] (not by the greedy ATP search schedule), so callers
     such as [hammer_hook] can generate distinct problem sets for each
     requested predictor/count even when GSMode is enabled. *)
  Features.predict ctx hyps goal

(* With GSMode 0 the provers run in the parent, so the batch is the one proof
   they found and there are no slots to exclude: [retry_available] is
   false. *)
let no_slot pname info =
  let proof = ref (Some (0, pname, info)) in
  { next = (fun () -> let ret = !proof in proof := None; ret);
    ready = (fun () -> []);
    slots = (fun () -> ([], []));
    stop = (fun () -> ()) }

let do_predict ctx slots hyps deps goal =
  if !Opt.gs_mode > 0 then
    let fname = Features.extract ctx hyps goal in
    let seq =
      List.map
        begin fun (idx, ((pname, prover), (pred_method, preds_num))) ->
          (idx,
           (pname ^ " (" ^ pred_method ^ "-" ^ string_of_int preds_num ^ ")",
            prover,
            fun () -> greedy_selected_deps ctx pred_method preds_num fname))
        end
        slots
    in
    let clean () = Features.clean fname in
    run_gs_provers hyps deps goal clean seq
  else (* Opts.gs_mode = 0 *)
    let deps1 = Features.predict ctx hyps goal in
    let (pname, info) = Provers.predict deps1 hyps deps goal in
    no_slot pname info

let do_choice slots hyps deps goal lems =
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
      List.map
        (fun (idx, ((pname, prover), ())) -> (idx, (pname, prover, fun () -> deps1)))
        slots
    in
    run_gs_provers hyps deps goal (fun () -> ()) seq
  else (* Opts.gs_mode = 0 *)
    let (pname, info) = Provers.predict deps1 hyps deps goal in
    no_slot pname info

(* What to run in place of the hammer tactic, with [space] before each tactic *)
let report_script space tacs =
  Msg.info ("Replace the hammer tactic with:" ^ space ^ String.concat ("." ^ space) tacs)

let run_pretactics success =
  if !Opt.sauto_timelimit = 0 then
    Proofview.tclZERO (Failure "timeout")
  else
    Tacbest.run_best !Opt.sauto_timelimit (Tacbest.hammer_pretactics ()) [] success
      (fun () -> Proofview.tclZERO (Failure "timeout"))

(* [commands] are tactics that were run before. *)
let try_sauto commands =
  run_pretactics (fun str tac -> report_script " " (commands @ [str]); tac)

(***************************************************************************************)

let provers_detected = ref false

(* A round's batch with what [hammer_main_tac] needs to go on from it:
   [tried] and [once] as they were when it started. *)
type round = {
  batch : gs_batch;
  tried : int list;
  once : int list;
}

(* Runs the provers on the goal that [goal_with] gives, with the hypotheses and
   the accessible objects given.  [reconstruct_goal] runs a stage of
   [run_tactics] with the arguments it gets. *)
let hammer_main_tac (hyps, defs) evar_ids siblings env sigma gl mode reconstruct_goal =
  let goal = goal_with evar_ids siblings env sigma gl in
  (* Both take the slots already tried. *)
  let (run_provers, slots_remain) =
    match mode with
    | Prediction ->
       let ctx = make_extraction_ctx hyps defs goal in
       let slots = remaining_slots greedy_predictor_sequence in
       ((fun tried -> do_predict ctx (slots tried) hyps defs goal),
        (fun tried -> not (List.is_empty (slots tried))))
    | Choice glems ->
       let slots = remaining_slots choice_prover_sequence in
       ((fun tried ->
          (* An empty lemma list is allowed: then the premises are the
             definitions directly referenced by the goal or the hypotheses. *)
          do_choice (slots tried) hyps defs goal (get_given_lemmas env sigma glems)),
        (fun tried -> not (List.is_empty (slots tried))))
  in
  let reconstruction_failure_msg =
    "proof reconstruction failed.\nYou may try increasing the reconstruction time limit with 'Set Hammer ReconstrLimit N' (default: 5s).\nOther options are to disable the ATP which found this proof (Unset Hammer CVC5/Vampire/Eprover/Z3), or try to prove the goal manually using the displayed dependencies. Note that if the proof found by the ATP is inherently classical, it can never be reconstructed with CoqHammer's intuitionistic proof search procedure. As a last resort, you may also try enabling legacy reconstruction tactics with 'From Hammer Require Reconstr'." ^
    if Id.Set.is_empty evar_ids &&
       not (Termops.occur_existential sigma (Proofview.Goal.concl gl)) then ""
    else
      "\nThe value of an existential variable cannot use what a later case analysis gives, such as the witness of an existential hypothesis or lemma. If it needs that, run hammer before the variable is introduced (e.g. before eexists)."
  in
  (* The siblings may be too hard, so the provers get one round with them. *)
  let retry_available tried =
    !Opt.gs_mode > 0 && siblings = [] && slots_remain tried
  in
  if !Opt.debug_mode then
    Msg.info ("Found " ^ string_of_int (List.length defs) ^
                " accessible Coq objects.");
  let reconstruction_args info =
    let (deps, defs, inverts, used_ids) = get_tac_args env info in
    (hyps_to_clear env sigma gl evar_ids siblings used_ids, deps, defs, inverts)
  in
  (* What [run_tactics] gets, which identifies an ATP proof. *)
  let args_key (clear_ids, deps, defs, inverts) =
    (List.map Id.to_string clear_ids,
     List.sort Stdlib.compare (List.map (Utils.constr_to_string sigma) deps),
     List.map Utils.constant_to_string defs,
     List.map Utils.inductive_to_string inverts)
  in
  (* An ATP proof with its premise count (taken before minimization, which
     runs only for a proof about to be tried) and its key. *)
  let candidate (_, pname, info) =
    let (_, deps, defs, inverts) as args = reconstruction_args info in
    (List.length deps + List.length defs + List.length inverts,
     args_key args, pname, info)
  in
  (* The batch's proofs that have arrived and are not yet tried, without those
     whose key is in [seen]. *)
  let arrived rd seen pending =
    List.filter
      (fun (_, key, _, _) -> not (List.mem key seen))
      (pending @ List.map candidate (rd.batch.ready ()))
  in
  (* A round runs a batch of provers and reconstructs each ATP proof the
     moment it is chosen, while the batch's other jobs go on running.  Most
     proofs that can be reconstructed are by the first stage, so each proof
     that has arrived goes through it before any goes through a later one.
     The proof with the fewest premises is tried first, since sauto's search
     space grows with the premises it is given; ties keep their order.  When
     every proof that has arrived has failed at all stages, the next one is
     awaited, and when the batch has nothing left the provers are rerun
     without the slots that are done.  A candidate is launched at most twice:
     once fresh and once more after preemption.  [count] is the number of ATP
     proofs tried, [seen] has their keys, and [started] the next stage and the
     arguments of those with a stage left. *)
  let rec attempt count tried once seen =
    let (batch, remove_temp_dir) =
      Opt.with_kept_temp_dir (fun () -> run_provers tried)
    in
    let stopped = ref false in
    let stop () =
      if not !stopped then
        begin
          stopped := true;
          (* a stopped batch need not be kept alive until the next call *)
          stop_open_batch := (fun () -> ());
          batch.stop ();
          remove_temp_dir ()
        end
    in
    stop_open_batch := stop;
    let rd = { batch = { batch with stop }; tried; once } in
    match batch.next () with
    | None when seen <> [] -> raise (HammerFailure reconstruction_failure_msg)
    | None -> atp_failure ()
    | Some proof -> next_proof rd count seen [candidate proof] []
  and next_proof rd count seen pending started =
    match arrived rd seen pending, started with
    | first :: rest as pending, _ when count <= !Opt.reconstr_retries ->
       let best =
         List.fold_left
           (fun ((n, _, _, _) as best) ((m, _, _, _) as proof) ->
              if m < n then proof else best)
           first rest
       in
       try_proof rd count seen best (List.filter (fun p -> p != best) pending) started
    | pending, first :: rest ->
       let ((stage, args) as next) =
         List.fold_left
           (fun best proof -> if fst proof < fst best then proof else best) first rest
       in
       reconstruct rd count seen stage args pending
         (List.filter (fun p -> p != next) started)
    | _, [] ->
       begin
         match rd.batch.next () with
         | Some proof -> next_proof rd count seen [candidate proof] []
         | None ->
            rd.batch.stop ();
            let (finished, preempted) = rd.batch.slots () in
            let promoted =
              List.filter (fun idx -> List.mem idx rd.once) preempted
            in
            let tried = promoted @ finished @ rd.tried in
            let once =
              List.filter
                (fun idx ->
                   not (List.mem idx promoted) && not (List.mem idx finished))
                rd.once @
              List.filter (fun idx -> not (List.mem idx rd.once)) preempted
            in
            if retry_available tried then
              attempt count tried once seen
            else
              raise (HammerFailure reconstruction_failure_msg)
       end
  and try_proof rd count seen (_, key, pname, info) pending started =
    let info =
      Opt.with_temp_dir (fun () -> report_success pname info hyps defs goal)
    in
    let args = reconstruction_args info in
    (* minimization may lead to a proof already tried *)
    if List.mem (args_key args) seen then
      next_proof rd count (key :: seen) pending started
    else
      begin
        Msg.info ("Reconstructing the proof...");
        reconstruct rd (count + 1) (key :: args_key args :: seen) 0 args pending started
      end
  and reconstruct rd count seen stage args pending started =
    reconstruct_goal stage args
      begin fun more ->
        let started = if more then started @ [(stage + 1, args)] else started in
        let pending = arrived rd seen pending in
        let (finished, running) = rd.batch.slots () in
        let retry_exists =
          pending <> [] || running <> [] ||
          retry_available (finished @ rd.tried)
        in
        let retry = retry_exists && count <= !Opt.reconstr_retries in
        if started <> [] then
          next_proof rd count seen pending started
        else if retry then
          begin
            Msg.info "Proof reconstruction failed for this ATP proof; trying another ATP proof...";
            next_proof rd count seen pending []
          end
        else
          let msg =
            if retry_exists then
              reconstruction_failure_msg ^
              "\nYou may allow more ATP-proof retries with 'Set Hammer ReconstrRetries N' (default: 3)."
            else
              reconstruction_failure_msg
          in
          raise (HammerFailure msg)
      end
      begin fun k ->
        Msg.info ("Trying reconstruction batch " ^ string_of_int k ^ "...")
      end
  in
  attempt 0 [] [] []

(* [commands] are tactics that were run before. *)
let reconstruct_goal sigma commands stage (clear_ids, deps, defs, inverts) =
  run_tactics stage clear_ids deps defs inverts
    begin fun tac ->
      Msg.info ("Tactic " ^ tac ^ " succeeded.");
      let clear =
        if clear_ids = [] then []
        else ["clear " ^ String.concat " " (List.map Id.to_string clear_ids)]
      in
      report_script "\n\t"
        (commands @ clear @
           [tac ^ mk_lst_str " use:" (List.map (Utils.constr_to_string sigma) deps) ^
              mk_lst_str " unfold:" (List.map Utils.constant_to_string defs) ^
                mk_lst_str " inv:" (List.map Utils.inductive_to_string inverts) ^ "."])
    end

let warn_shared () =
  Msg.info "The values of existential variables were chosen without the other goals that share them"

(* [tac], with a warning if it sets an existential variable that the [siblings]
   share, since the value may spoil them *)
let warn_if_shared siblings tac =
  Proofview.tclEVARMAP >>= fun before ->
  tac <*>
  Proofview.tclEVARMAP >>= fun after ->
  if Evar_goal.sets_shared before after siblings then warn_shared ();
  Proofview.tclUNIT ()

(* Proves the goal with values of its existential variables for which the
   [siblings] hold too.  [prove_joint] finds the values: it gets the evar map with
   those applied to variables expanded and a tactic that makes the goal, without
   the given hypotheses, the conjunction with the siblings, and proves that.  This
   proof is dropped, and [prove] proves the goal after the tactics that it gets,
   which set the values. *)
let with_siblings evar_ids siblings env sigma gl prove_joint prove =
  let open Proofview.Unsafe in
  let concl = Proofview.Goal.concl gl and hyps = decls_of gl evar_ids in
  let (expanded, _) = Evar_goal.expand_applied_evars env sigma hyps concl in
  let set_joint_goal clear_ids =
    let (sigma, goal) = Evar_goal.joint_goal env expanded clear_ids siblings concl in
    tclEVARS sigma <*> tclSETGOALS [Proofview.with_empty_state goal]
  in
  prove_joint expanded set_joint_goal <*>
  Proofview.tclEVARMAP >>= fun solved ->
  let (sigma, commands) = Evar_goal.instantiate env sigma solved hyps concl in
  tclEVARS sigma <*>
    tclSETGOALS [Proofview.goal_with_state (Proofview.Goal.goal gl) (Proofview.Goal.state gl)] <*>
    warn_if_shared siblings (prove sigma commands)

let sauto_with_siblings evar_ids siblings env sigma gl =
  if siblings.Evar_goal.statements = [] then
    Proofview.tclZERO Not_found
  else
    with_siblings evar_ids siblings env sigma gl
      (fun _ set_joint_goal -> set_joint_goal [] <*> run_pretactics (fun _ tac -> tac))
      (fun _ commands -> try_sauto commands)

(* An ATP proof goes only through the first stage with the siblings, since one
   tactic has to prove them all. *)
let hammer_with_siblings context evar_ids siblings env sigma gl mode =
  let proved = ref None in
  with_siblings evar_ids siblings env sigma gl
    begin fun sigma set_joint_goal ->
      hammer_main_tac context evar_ids siblings.Evar_goal.statements env sigma gl mode
        begin fun stage ((clear_ids, deps, defs, inverts) as args) fail batch ->
          set_joint_goal clear_ids <*>
            run_tactics stage [] deps defs inverts (fun _ -> proved := Some args)
              (fun _ -> fail false) batch
        end
    end
    begin fun sigma commands ->
      let args = Option.get !proved in
      let rec prove stage =
        reconstruct_goal sigma commands stage args
          (fun more ->
             if more then prove (stage + 1)
             else raise (HammerFailure "proof reconstruction failed."))
          ignore
      in
      prove 0
    end

exception Shared_value

(* Proves [goal] by sauto.  If this sets an existential variable that the
   [siblings] share, [joint] is tried first, since the value may spoil them. *)
let sauto_alone goal siblings joint =
  run_pretactics begin fun str tac ->
    let check_shared =
      Proofview.tclEVARMAP >>= fun before ->
      tac <*>
      Proofview.tclEVARMAP >>= fun after ->
      if Evar_goal.sets_evar before after goal &&
         Evar_goal.sets_shared before after (Lazy.force siblings)
      then Proofview.tclZERO Shared_value
      else Proofview.tclUNIT (report_script " " [str])
    in
    Proofview.tclORELSE check_shared
      begin function
        | (Shared_value, _) ->
           Proofview.tclORELSE (joint ())
             (fun _ -> warn_shared (); report_script " " [str]; tac)
        | (e, info) -> Proofview.tclZERO ~info e
      end
  end

let hammer_tac mode =
  Proofview.Goal.enter
    begin fun gl ->
    let env = Proofview.Goal.env gl in
    let sigma = Proofview.Goal.sigma gl in
    let goal = Proofview.Goal.goal gl in
    let siblings_with evar_ids =
      Evar_goal.siblings env sigma goal (decls_of gl evar_ids)
        (Proofview.Goal.concl gl)
    in
    (* The tactics see all hypotheses, so they may set what only an unlinked one
       shares. *)
    let evar_ids = lazy (Evar_goal.evar_hyps env sigma (Proofview.Goal.hyps gl)) in
    let siblings = lazy (siblings_with (Lazy.force evar_ids)) in
    let context =
      lazy
        (let (readable, hyps) =
           read_hyps (Lazy.force siblings).Evar_goal.statements env sigma gl
         in
         (readable, (hyps, get_defs env sigma)))
    in
    let run tac =
      closing_batch (fun () -> try_tactic (fun () -> tac (snd (Lazy.force context))))
    in
    let joint evar_ids siblings =
      run (fun context -> hammer_with_siblings context evar_ids siblings env sigma gl mode)
    in
    let alone evar_ids =
      run begin fun context ->
        let (sigma, commands) =
          Evar_goal.expand_applied_evars env sigma (decls_of gl evar_ids)
            (Proofview.Goal.concl gl)
        in
        Proofview.Unsafe.tclEVARSADVANCE sigma <*>
          warn_if_shared (Lazy.force siblings)
            (hammer_main_tac context evar_ids [] env sigma gl mode
               (reconstruct_goal sigma commands))
      end
    in
    let retry tac msg next =
      Proofview.tclORELSE tac (fun _ -> Msg.info ("Retrying " ^ msg); next ())
    in
    (* The siblings may be too hard or false, so the goal is then tried alone. *)
    let attempt limit evar_ids =
      let near = siblings_with evar_ids in
      if near.Evar_goal.statements = [] then
        alone evar_ids
      else
        retry
          (limit (fun () -> joint evar_ids { near with shared = (Lazy.force siblings).shared }))
          "without the other goals that share existential variables"
          (fun () -> alone evar_ids)
    in
    (* The hypotheses whose existential variables are not linked to the goal are
       rarely needed, so they come last. *)
    let run_provers () =
      let (readable, _) = Lazy.force context in
      let linked = Id.Set.inter (linked_hyps env sigma gl) readable in
      let attempt_linked = attempt (fun tac -> tac ()) linked in
      if Id.Set.equal linked readable then
        attempt_linked
      else
        retry attempt_linked
          ("with the hypotheses that mention existential variables: " ^
             names_of_hyps gl (Id.Set.diff readable linked))
          (fun () -> attempt quickly readable)
    in
    let with_provers tac =
      try_tactic begin fun () ->
        if not !provers_detected then
          begin
            Msg.info "Detecting provers...";
            provers_detected := Provers.detect ()
          end;
        if !provers_detected then tac ()
        else
          Tacticals.tclZEROMSG (Pp.str "No ATPs found. See https://coqhammer.github.io for instructions on how to install the provers.")
      end
    in
    let sauto_joint () =
      sauto_with_siblings (Lazy.force evar_ids) (Lazy.force siblings) env sigma gl
    in
    let quick_joint () =
      quickly (fun () ->
        with_provers (fun () -> joint (fst (Lazy.force context)) (Lazy.force siblings)))
    in
    Proofview.tclORELSE
      (sauto_alone goal siblings
         (fun () -> Proofview.tclORELSE (sauto_joint ()) (fun _ -> quick_joint ())))
      (fun _ -> Proofview.tclORELSE (sauto_joint ()) (fun _ -> with_provers run_provers))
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
          let defs1 =
            Hhlib.with_ref Opt.predict_method pred_method (fun () ->
              Hhlib.with_ref Opt.predictions_num n (fun () ->
                let ctx = make_extraction_ctx hyps defs goal in
                Opt.with_temp_dir (fun () -> Features.predict ctx hyps goal)))
          in
          Msg.notice (Hhlib.sfold Hh_term.get_hhdef_name ", " defs1)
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
    let (_, (const, opaque, kind, ty, trm)) = hhdef_of_global env sigma glob in
    Msg.notice (Hh_term.string_of_hhterm const ^ " = ");
    Msg.notice (Hh_term.string_of_hhterm (Hh_term.force_hhterm trm));
    Msg.notice (" : " ^ Hh_term.string_of_hhterm (Hh_term.force_hhterm ty));
    Msg.notice (" : " ^ Hh_term.string_of_hhterm kind);
    if opaque then Msg.notice ("(opaque)")
  with Not_found ->
    Msg.error ("Not found: " ^ name)

let hammer_transl name0 =
  let env, sigma = let e = Global.env () in e, Evd.from_env e in
  try
    let glob = Utils.get_global name0 in
    let (_, def) = hhdef_of_global env sigma glob in
    let name = Hh_term.get_hhdef_name def in
    Coq_transl.remove_def name;
    Coq_transl.reinit (get_defs env sigma);
    List.iter
      begin fun (n, a) ->
        if not (Hhlib.string_begins_with n "_HAMMER_") then
          Msg.notice (n ^ ": " ^ Coqterms.string_of_coqterm a)
      end
      (Coq_transl.translate name)
  with Not_found ->
    Msg.error ("Not found: " ^ name0)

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
        Tptp_out.write_fol_problem (Tptp_out.format_of_file fname) (output_string oc)
          (Coq_transl.get_axioms [name])
          ("_HAMMER_DIAGNOSTIC",
           Coqterms.Equal(Coqterms.Const "$True", Coqterms.Const "$True"));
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
      Coq_transl.reinit_problem (goal :: hyps @ defs)
        (List.map Hh_term.get_hhdef_name hyps);
      List.iter
        begin fun (n, a) ->
          Msg.notice (n ^ ": " ^ Coqterms.string_of_coqterm a)
        end
        (Coq_transl.translate name);
      Tacticals.tclIDTAC
    end

let hammer_dump_tac fname =
  try_goal_tactic
    begin fun gl ->
      let env = Proofview.Goal.env gl in
      let sigma = Proofview.Goal.sigma gl in
      let (goal, hyps, defs) = get_goal_context env sigma gl in
      let ctx = make_extraction_ctx hyps defs goal in
      let defs1 = Opt.with_temp_dir (fun () -> dump_deps ctx hyps goal) in
      let path = Opt.resolve_dump_path fname in
      Provers.write_atp_files [(Tptp_out.format_of_file path, path)] defs1 hyps defs goal;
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

let hammer_hook_tac prefix name =
  let premises = [("knn", 32); ("knn", 64); ("knn", 128); ("knn", 256); ("knn", 1024);
                  ("nbayes", 32); ("nbayes", 64); ("nbayes", 128); ("nbayes", 256); ("nbayes", 1024)]
  and provers = [("vampire", Provers.extract_vampire_data); ("eprover", Provers.extract_eprover_data);
                 ("z3", Provers.extract_z3_data); ("cvc5", Provers.extract_cvc5_data);
                 ("cvc5max", Provers.extract_cvc5_data)]
  in
  let premise_prover_lst = Hhlib.mk_all_pairs premises provers
  in
  try_goal_tactic_nofail begin fun gl ->
    Msg.info ("Processing theorem " ^ name ^ "...");
    try
      if check_goal_prop gl then
        begin
          let fopt = open_in "coqhammer.opt" in
          let str = input_line fopt in
          close_in fopt;
          if str = "check" then
            Tacticals.tclIDTAC
          else if str = "gen-atp" then
            begin
              let env = Proofview.Goal.env gl in
              let sigma = Proofview.Goal.sigma gl in
              Opt.search_blacklist := false;
              Opt.filter_program := true;
              Opt.filter_classes := true;
              Opt.filter_hurkens := true;
              let (goal, hyps, defs) = get_goal_context env sigma gl in
              let ctx = make_extraction_ctx hyps defs goal in
              List.iter
                begin fun (met, n) ->
                  let str = met ^ "-" ^ string_of_int n in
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
                  let write = Provers.write_atp defs1 hyps defs goal in
                  (* Stable format for the premise-screening summarizer. Only
                     accessible, nontrivial seed constants are counted;
                     [none] denotes an empty seed, and an even seed uses its
                     lower middle occurrence count as the median. Per-goal
                     paired publication avoids append races under [make -j]
                     and makes [.p] the marker for a complete
                     [.smt2]/[.meta]/[.p] set. *)
                  Paired_output.write
                    ~commit_path:(problem_base ^ ".p")
                    ~write_commit:(write Tptp_out.Tptp)
                    ~companions:
                      [(problem_base ^ ".smt2", write Tptp_out.Smtlib);
                       (problem_base ^ ".meta",
                        fun oc -> write_selection_metadata oc metadata)]
                end
                premises;
              Msg.info ("Done processing " ^ name ^ ".\n");
              Tacticals.tclIDTAC
            end
          else if str = "reconstr" then
            begin
              let rec hlp lst =
                match lst with
                | ((prem_sel, prem_num), (prover, extract)) :: lst2 ->
                   begin
                     let str = prover ^ "-" ^ prem_sel  ^ "-" ^ string_of_int prem_num
                     in
                     let dir = "atp/o/" ^ str
                     and odir = "out/" ^ str
                     in
                     let fname = dir ^ "/" ^ name ^ ".p"
                     and ofname =  odir ^ "/" ^ name ^ ".out"
                     in
                     ignore (Sys.command ("mkdir -p " ^ odir));
                     if Provers.proof_found fname &&
                       not (Sys.file_exists ofname)
                     then
                       let pid = Unix.fork () in
                       if pid = 0 then
                         begin
                           let env = Proofview.Goal.env gl in
                           let sigma = Proofview.Goal.sigma gl in
                           try
                             try_fun
                               begin fun () ->
                                 Msg.info ("Reconstructing theorem " ^ name ^ " (" ^ str ^ ")...");
                                 let info = extract fname in
                                 let (deps, defs, inverts, used_ids) = get_tac_args env info in
                                 let evar_ids = linked_hyps env sigma gl in
                                 let clear_ids = hyps_to_clear env sigma gl evar_ids [] used_ids in
                                 let rec go stage =
                                   run_tactics stage clear_ids deps defs inverts
                                     begin fun tac ->
                                       let msg = "Success " ^ name ^ " " ^ str ^ " " ^ tac in
                                       ignore (Sys.command ("echo \"" ^ msg ^ "\" > \"" ^ ofname ^ "\""));
                                       Msg.info msg;
                                       Unix._exit 0
                                     end
                                     begin fun more ->
                                       if more then
                                         go (stage + 1)
                                       else
                                         let msg = "Failure " ^ name ^ " " ^ str in
                                         ignore (Sys.command ("echo \"" ^ msg ^ "\" > \"" ^ ofname ^ "\""));
                                         Msg.info msg;
                                         Unix._exit 1
                                     end
                                     (fun _ -> ())
                                 in
                                 go 0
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
                     else
                       hlp lst2
                   end
                | [] ->
                   Tacticals.tclIDTAC
              in
              hlp premise_prover_lst
            end
          else if str = "prove" then
            begin
              let odir = "out/" in
              let ofname =  odir ^ "/" ^ name ^ ".out" in
              ignore (Sys.command ("mkdir -p " ^ odir));
              if not (Sys.file_exists ofname) then
                let pid = Unix.fork () in
                if pid = 0 then
                  try
                    ignore (Sys.command ("echo \"Failure " ^ name ^ "\" > \"" ^ ofname ^ "\""));
                    try_fun
                      begin fun () ->
                        Msg.info ("Proving theorem " ^ name ^ "...");
                        Proofview.tclORELSE
                          (Proofview.tclBIND
                             (ltac_timeout !Opt.reconstr_timelimit "Tactics.fcrush" [])
                             (fun _ ->
                               let msg = "Success " ^ name in
                               ignore (Sys.command ("echo \"" ^ msg ^ "\" > \"" ^ ofname ^ "\""));
                               Msg.info msg;
                               Unix._exit 0))
                          begin fun _ ->
                            let msg = "Failure " ^ name in
                            ignore (Sys.command ("echo \"" ^ msg ^ "\" > \"" ^ ofname ^ "\""));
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
            end
          else
            failwith ("Unknown option in coqhammer.opt: " ^ str)
        end
      else
        begin
          Msg.info "Goal not a proposition.\n";
          Tacticals.tclIDTAC
        end
    with Sys_error s ->
      Msg.notice ("Warning: " ^ s);
      Tacticals.tclIDTAC
  end
