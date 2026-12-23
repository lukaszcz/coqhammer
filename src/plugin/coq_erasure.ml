(* Classification of inductive instances for proof/content erasure.

   This module only chooses the translation path.  CPropSingleton/CEmpty cover
   proof-only matches, CSubset/CEnum cover shallow expansion of informative
   payloads, and CRegular leaves the ordinary translation unchanged. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts

type index_eqs = (int * coqterm) list
type index_formals = (string * coqterm) list

type enum_constructor = {
  enum_name : string;
  enum_args : (string * coqterm) list;
  enum_payloads : (string * coqterm) list;
  enum_solved : (string * int) list;
  enum_index_eqs : index_eqs;
}

type enum_data = {
  enum_constructors : enum_constructor list;
  enum_index_formals : index_formals;
}

type ind_class =
  | CEmpty
  | CPropSingleton
  | CSubset of {
      carrier_idx : int;
      carrier_name : string;
      subset_args : (string * coqterm) list;
      prop_args : (string * coqterm) list;
      solved : (string * int) list;
      index_eqs : index_eqs;
      index_formals : index_formals;
    }
  | CEnum of enum_data
  | CRegular

let instantiate formals actuals tm =
  if List.length formals <> List.length actuals then
    invalid_arg "Coq_erasure.instantiate: index arity mismatch"
  else
    subst_params formals actuals tm

type arg_info = {
  arg_index : int;
  arg_name : string;
  arg_ty : coqterm;
  arg_is_prop : bool;
}

type ctor_info = {
  ctor_name : string;
  ctor_args : arg_info list;
  ctor_solved : (int * int) list;
  ctor_eqs : index_eqs;
  ctor_index_formals : index_formals;
}

type memo_class =
  | MEmpty
  | MPropSingleton
  | MSubset of int * int list
  | MEnum of (string * int list) list
  | MRegular

(* The bindings of [ctx] that the classification of an occurrence at [params]
   can read: the free variables of the parameters, closed under the free
   variables of their types.  [ctx] is innermost-first and a binder's type
   mentions only binders to its right, so one left-to-right pass collects them
   all. *)
let context_slice ctx params =
  let rec hlp needed acc = function
    | [] -> List.rev acc
    | ((name, ty) as binding) :: ctx2 ->
        if List.exists (var_occurs name) needed then
          hlp (ty :: needed) (binding :: acc) ctx2
        else
          hlp needed acc ctx2
  in
  hlp params [] ctx

(* Keyed on the occurrence itself -- the inductive, its actual parameters and
   the context slice those parameters are typed in -- so that the shape can be
   looked up before any constructor telescope is destructed.  The shapes
   carrying no occurrence-specific data are then answered from the key alone;
   so is every key whose validated verdict was [CRegular], since it is stored
   as [MRegular] whatever its declaration-level shape.

   The slice is part of the key, and not merely the propositional verdicts of
   the parameters themselves: binder names come verbatim from Rocq, so two
   premises of one problem can both bind a variable printed [T], one at
   [nat -> Prop] and one at [nat -> Type].  The parameter terms are then equal
   and so are their verdicts (neither [T] is a proposition), while a
   constructor field [T 0] is propositional in the one context and informative
   in the other.

   What the key does *not* record is [Defhash].  The rest of the classification
   is read from there -- the declaration itself, and, through
   [Coq_typing.check_prop], the type of every constant the key mentions.  A
   local hypothesis reaches the translation as a [$Var], which
   [Coq_convert.to_coqterm] lowers to a [Const], so a parameter that is a
   hypothesis [H] contributes its bare name to the key and its type only to
   [Defhash]; two goals of one session both binding [H], at [nat -> Prop] and
   at [nat -> Set], produce the same key and different verdicts.  A constant
   absent from [Defhash] is likewise classified as informative and would change
   verdict once premise selection admits it.  The memo is therefore valid for
   exactly one [Defhash] population and is cleared wherever that population
   changes: [Coq_transl.reinit], [Coq_transl.remove_def] and
   [Coq_transl.cleanup]. *)
let memo :
      ((string * coqterm list * (string * coqterm) list), memo_class) Hashtbl.t =
  Hashtbl.create 257

(* The answers of [fixpoint_siblings], by the name of the definition. *)
let fixpoint_siblings_memo : (string, string option list) Hashtbl.t =
  Hashtbl.create 64

(* The readings of [read_constructor], by the name of the constructor, each
   as the number of its fields and the closed term binding them over its
   result. *)
let constructor_readings : (string, int * coqterm) Hashtbl.t =
  Hashtbl.create 64

(* The answers of [is_subset_decl], by the name of the inductive. *)
let subset_decls : (string, bool) Hashtbl.t = Hashtbl.create 64

(* The argument telescopes of the declarations that can be converted, each with
   the target of the type as its last entry. *)
let telescopes : (string, (string * coqterm) list option) Hashtbl.t =
  Hashtbl.create 64

(* The answers of [is_plain_data]. *)
let plain_types : (coqcontext * coqterm, bool) Hashtbl.t = Hashtbl.create 64

let clear () =
  Hashtbl.clear memo;
  Hashtbl.clear subset_decls;
  Hashtbl.clear telescopes;
  Hashtbl.clear plain_types;
  Hashtbl.clear fixpoint_siblings_memo;
  Hashtbl.clear constructor_readings

exception Not_classifiable

let check_prop ctx ty =
  try Coq_typing.check_prop ctx ty
  with e when Hammer_errors.recoverable e -> raise Not_classifiable

let get_inductive name =
  match Coq_typing.find_def name with
  | Some (_, IndType(_, constrs, params_num), ind_ty, ind_sort) ->
      Some (constrs, params_num, ind_ty, ind_sort)
  | _ -> None

let complete_inductive constrs = List.for_all Defhash.mem constrs

(* A blacklisted constructor of a visible inductive (see [complete_inductive])
   makes this lookup fail on well-formed input.  Report it the way the case
   path always did, instead of letting the bare [Failure] surface as an
   unexplained internal bug. *)
let constructor_def cname =
  try Defhash.find cname with Failure _ ->
    raise (Hammer_errors.HammerError
             ("internal translation error: missing constructor declaration: " ^ cname))

let rec telescope_length = function
  | Prod (_, _, body) -> 1 + telescope_length body
  | Let (_, (_, _, body)) -> telescope_length body
  | _ -> 0

let is_prop_inductive ind_sort ind_ty =
  ind_sort = SortProp || Coq_typing.check_type_target_is_prop ind_ty

(* The index suffix of an inductive's declared telescope [type_args],
   instantiated at the occurrence [params].  [type_args] is taken rather than
   the arity itself because [Coq_typing.get_type_args] refreshes every binder,
   so a caller that already destructed the arity must pass its own result
   instead of provoking a second, differently named one. *)
let index_formals_of type_args params params_num =
  let param_formals = Hhlib.take params_num type_args in
  List.map
    (fun (name, ty) -> (name, subst_params param_formals params ty))
    (Hhlib.drop params_num type_args)

(* The informative/propositional verdict of every position of an index
   telescope, decided left to right in the extended context.  The fording
   patterns kept by [constructor_info], the index equalities emitted for a
   case predicate and the rigid-clash pruning of case branches all key off the
   same positions, so they all read this one mask. *)
let informative_index_mask ctx index_formals =
  let rec hlp formal_ctx acc = function
    | [] -> List.rev acc
    | (name, ty) :: formals ->
        hlp ((name, ty) :: formal_ctx)
          (not (Coq_typing.check_prop formal_ctx ty) :: acc) formals
  in
  hlp ctx [] index_formals

let is_sort = function
  | SortProp | SortSet | SortType -> true
  | _ -> false

(* For every position of an index telescope, whether its type is neither a
   proposition nor a sort: [informative_index_mask] without the positions
   that hold types. *)
let term_index_mask ctx index_formals =
  List.map2
    (fun (_, ty) informative -> informative && not (is_sort ty))
    index_formals (informative_index_mask ctx index_formals)

type forded_index = {
  ford_arg : string;
  ford_arg_index : int;
  ford_index_pos : int;
  ford_value : coqterm;
}

type fording = {
  ford_solved : forded_index list;
  ford_patterns : coqterm list;
  ford_eqs : index_eqs;
}

(* The fording rule itself, shared by the guard and the case paths.  A result
   index position solves a constructor argument when the position is
   informative per [informative_index_mask], its pattern is that bare argument
   and no earlier position already solved it.  A solved argument is not
   quantified but instantiated with the corresponding entry of [replacements] --
   the index formal for the classification, the occurrence's actual index for a
   case branch -- and every other informative position contributes a residual
   equation between the index and its pattern.  The two paths must agree: a
   pattern shape forded on one side alone would give a family guard-side index
   equations that its branch equations do not match.

   [mask], [replacements] and [patterns] are walked in lockstep and the walk
   stops with the shortest of them, leaving the remaining patterns untouched.
   That is what the case path relies on for an occurrence which does not expose
   its family: it passes no indices and an empty mask, and nothing is forded.
   A caller which does require the three to align -- the classification, whose
   patterns and formals both come from the declaration -- checks that itself.

   Instantiating a solved argument reaches every pattern and every residual
   equation, not only the positions that follow it: a solved argument leaves
   the constructor telescope, so an earlier position mentioning it -- a family
   indexed by both [S n] and [n], say -- would otherwise keep a reference no
   consumer binds any more.  [simple_subst] is enough for that: the binders of
   a pattern come from the global binder refresh of [constructor_index_data],
   so none of them can capture a free variable of a replacement. *)
let ford_indices mask replacements args patterns =
  let find_arg name =
    let rec find idx = function
      | [] -> None
      | (name2, _) :: args2 -> if name = name2 then Some idx else find (idx + 1) args2
    in
    find 0 args
  in
  let rec hlp pos solved eqs seen mask replacements patterns =
    match mask, replacements, patterns with
    | keep :: mask2, value :: replacements2, pattern :: patterns2 ->
        let residual () =
          hlp (pos + 1) solved (if keep then (pos, pattern) :: eqs else eqs)
            (pattern :: seen) mask2 replacements2 patterns2
        in
        begin match pattern with
        | Var arg_name
             when keep && not (List.exists (fun s -> s.ford_arg = arg_name) solved) ->
            begin match find_arg arg_name with
            | Some arg_idx ->
                let entry =
                  { ford_arg = arg_name; ford_arg_index = arg_idx;
                    ford_index_pos = pos; ford_value = value }
                in
                let subst = simple_subst arg_name value in
                hlp (pos + 1) (entry :: solved)
                  (List.map (fun (pos2, tm) -> (pos2, subst tm)) eqs)
                  (value :: List.map subst seen)
                  mask2 replacements2
                  (List.map subst patterns2)
            | None -> residual ()
            end
        | _ -> residual ()
        end
    | _ ->
        { ford_solved = List.rev solved;
          ford_patterns = List.rev_append seen patterns;
          ford_eqs = List.rev eqs }
  in
  hlp 0 [] [] [] mask replacements patterns

(* Head reduction under the [opt_whnf_budget] fuel, resolving constants through
   [Defhash].  Every caller wants nothing but the head -- an inductive for an
   occurrence type, a constructor for a rigid-clash comparison -- and the fuel
   is what keeps a type-level function from being unfolded wholesale merely to
   answer a question about its head.  Running out is not an error: the term
   comes back unreduced, and the caller reads the head it failed to expose as
   the negative answer, which for every caller is the conservative one. *)
let reduce_head ?refold ?sibling ?exhausted tm =
  let unfold name = Option.map coqdef_value (Coq_typing.find_def name) in
  whnf_head ?refold ?sibling ?exhausted ~budget:opt_whnf_budget ~unfold
    ~is_constructor:Coq_typing.is_constructor tm

let budgeted_whnf tm = reduce_head tm

(* The single notion of "exactly saturated occurrence" shared by the guard and
   the case paths.  Both must agree: a family recognized on one side of the
   sequent but not on the other would receive index equations in its guards
   without the matching branch pruning.  The normalizer is the budgeted head
   reduction of [budgeted_whnf], which is built for exposing an inductive
   head and bounded against the type-level unfolding blow-up. *)
let saturated_occurrence ty =
  match flatten_app (budgeted_whnf ty) with
  | Const indname, args ->
      begin match get_inductive indname with
      | Some (_, params_num, ind_ty, _)
           when List.length args = telescope_length ind_ty ->
          Some (indname, Hhlib.take params_num args, Hhlib.drop params_num args)
      | _ -> None
      end
  | _ -> None

(* The raw value of the declaration [name] ([Defhash.source]), when it is a
   constant that is neither opaque nor a proof and both its type and its
   value can be encoded (an array of a type without [make] and [set] cannot).
   [peek_hhterm] leaves the raw definition as it found it.  A raw term holds no
   fresh identifier, which only its conversion mints, so two raw values are
   equal exactly when the kernel terms agree but for what the translation does
   not tell apart either. *)
let raw_value name =
  let open Hh_term in
  match Defhash.source name with
  | Some (Comb(Id "$Const", Id _), false, kind, ty, value)
      when kind <> Comb(Id "$Sort", Id "$Prop") ->
     begin
       try
         ignore (peek_hhterm ty);
         match peek_hhterm value with
         | Id "$Axiom" -> None
         | value -> Some value
       with Hammer_errors.HammerError _ -> None
     end
  | _ ->
     None

(* A sibling is accepted by its raw value, a name alone not being enough.
   Without the siblings a reading of the constructor result indices through
   another component falls back to the index as written. *)
let fixpoint_siblings name =
  let find () =
    match Option.bind (raw_value name) Coq_convert.fixpoint_block with
    | Some (binders, k, at) when List.length binders > 1 ->
       let modname =
         match String.rindex_opt name '.' with
         | Some i -> String.sub name 0 (i + 1)
         | None -> ""
       in
       List.mapi
         begin fun j binder ->
           let candidate = modname ^ binder in
           if j <> k && raw_value candidate = Some (at j) then
             Some candidate
           else
             None
         end
         binders
    | _ ->
       []
  in
  if not !opt_mutual_fixpoints then []
  else
    match Hashtbl.find_opt fixpoint_siblings_memo name with
    | Some siblings -> siblings
    | None ->
       let siblings = find () in
       Hashtbl.add fixpoint_siblings_memo name siblings;
       siblings

(* The result type of a constructor ([read_constructor]): its head (the
   inductive, or the whole [Equal (a, b)] for the lowered equality), its
   arguments, parameters included, with the indices at term positions
   exposed, and its telescope, parameters included. *)
type constructor_result = {
  result_head : coqterm;
  result_exposed : coqterm list;
  result_fields : (string * coqterm) list;
}

(* A term convertible to component [m] of the block that [folded] reduces
   to: the sibling at [m] applied to the arguments of [folded], when
   [folded] applies a definition [fun xs => fix ...] to exactly [xs]. *)
let sibling_term folded m =
  match flatten_app folded with
  | Const c, args ->
      begin match fixpoint_siblings c with
      | [] -> None
      | components ->
          let rec block arity = function
            | Lam (_, _, body) -> block (arity + 1) body
            | Fix (_, _, _, names, _, _)
                 when arity = List.length args &&
                      List.length names = List.length components ->
                Option.map (fun s -> mk_long_app (Const s) args)
                  (Option.flatten (List.nth_opt components m))
            | _ -> None
          in
          block 0 (coqdef_value (Defhash.find c))
      end
  | _ -> None

(* The declared type of the constructor [cname] split syntactically, when
   its result is an application of its own inductive: that inductive with
   its [get_inductive] data, the arguments of the result and the
   telescope.  [refresh_bvars] makes the binders globally fresh, named as
   [Coq_typing.destruct_type_app] names them, so substituting a [let] with
   [simple_subst] is capture-free. *)
let split_constructor cname =
  let rec peel ty acc =
    match ty with
    | Prod (name, aty, body) -> peel body ((name, aty) :: acc)
    | Let (value, (name, _, body)) -> peel (simple_subst name value body) acc
    | Cast (tm, _) -> peel tm acc
    | _ -> (ty, List.rev acc)
  in
  let (result, fields) =
    peel (refresh_bvars (coqdef_type (constructor_def cname))) []
  in
  match flatten_app result with
  | Const indname, args ->
      begin match get_inductive indname with
      | Some ((constrs, _, _, _) as ind) when List.mem cname constrs ->
          Some (indname, ind, args, fields)
      | _ -> None
      end
  | _ -> None

(* The first [n] binders of the arity [ty], split as [split_constructor]
   splits; only a type that is not yet a product is head-reduced, so that
   no domain is evaluated.  [None] when [n] products cannot be reached. *)
let split_arity n ty =
  let rec peel n ty acc =
    if n = 0 then Some (List.rev acc) else
      match ty with
      | Prod (name, aty, body) -> peel (n - 1) body ((name, aty) :: acc)
      | Let (value, (name, _, body)) ->
          peel n (simple_subst name value body) acc
      | Cast (tm, _) -> peel n tm acc
      | _ ->
          let exhausted = ref false in
          begin match reduce_head ~exhausted ty with
          | Prod _ | Let _ | Cast _ as ty2 when not !exhausted -> peel n ty2 acc
          | _ -> None
          end
  in
  peel n (refresh_bvars ty) []

(* [term_index_mask] at one position; a type [check_prop] cannot decide
   holds no term. *)
let is_term_position ctx ty =
  (try not (Coq_typing.check_prop ctx ty)
   with e when Hammer_errors.recoverable e -> false) && not (is_sort ty)

(* Whether the translation lifts [tm] itself, at a term position, to a symbol
   of its own ([$_lam_], [$_case_], [$_fix_], [$_cast_], [$_let_], [$_type_]
   or [$_prop_]); a cast of [$Proof] is the proof itself.  It must hold of
   every form that [Transl_terms.convert] and [convert_term] lift. *)
let is_lifted_form = function
  | Cast (Const "$Proof", _) -> false
  | Lam _ | Case _ | Fix _ | Cast _ | Let _ | Prod _ | Quant _ | Equal _ ->
      true
  | App (App (Const c, _), _) -> is_bin_logop c
  | App (Const "~", _) -> true
  | _ -> false

(* The outermost subterms of [tm] that [is_lifted_form] holds of: every other
   compound term is an application. *)
let lifted_subterms tm =
  let rec collect tm acc =
    if is_lifted_form tm then tm :: acc else
      match tm with
      | App (x, y) -> collect x (collect y acc)
      | _ -> acc
  in
  collect tm []

exception Exposure_exhausted

(* The exposed nodes allowed in one index. *)
let exposure_limit = 256

let free_occurrences name =
  fold_coqterm
    (fun ctx n tm ->
       match tm with
       | Var v when v = name && not (List.mem_assoc v ctx) -> n + 1
       | _ -> n)
    0

(* [tm] with the lets and casts of its application spine contracted, where
   the translation would lift them; a form under another binder is lifted
   whole with it.  Raises [Exposure_exhausted] when a zeta-reduction could
   exceed [exposure_limit] nodes. *)
let rec contract_conversions tm =
  match tm with
  | App (x, y) -> App (contract_conversions x, contract_conversions y)
  | Cast (Const "$Proof", _) -> tm
  | Cast (tm2, _) -> contract_conversions tm2
  | Let (value, (name, _, body)) ->
      if term_size body + free_occurrences name body * term_size value >
           exposure_limit
      then raise Exposure_exhausted;
      contract_conversions (substvar name value body)
  | _ -> tm

(* The result index [tm], typed in the constructor telescope [ctx], with its
   constructor heads exposed: each term met is contracted and head-reduced,
   refolding named fixpoints, under its own [opt_whnf_budget], and the term
   arguments of a saturated constructor application are exposed in turn,
   the constructor's declaration being read as written.  The exposure is
   all or nothing: when the fuel or [exposure_limit] runs out, or when the
   exposed term has a lifted subterm that the index as written lacks, the
   index as written is returned.  So the exposed index lifts no form that
   the written one does not. *)
let expose_index ctx tm =
  let nodes = ref 0 in
  let rec expose tm =
    incr nodes;
    if !nodes > exposure_limit then raise Exposure_exhausted;
    let tm = contract_conversions tm in
    let exhausted = ref false in
    let head =
      reduce_head ~refold:true ~sibling:sibling_term ~exhausted tm
    in
    if !exhausted then raise Exposure_exhausted;
    match flatten_app head with
    | Var _, [] -> head
    | Const c, args when Coq_typing.is_constructor c ->
        begin match split_constructor c with
        | Some (_, (_, params_num, _, _), _, formals)
             when List.length formals = List.length args ->
            mk_long_app (Const c) (expose_args params_num 0 formals args)
        | _ -> tm
        end
    | _ -> tm
  and expose_args params_num pos formals args =
    match formals, args with
    | (name, ty) :: formals2, arg :: args2 ->
        let arg2 =
          if pos >= params_num && is_term_position ctx ty then expose arg
          else contract_conversions arg
        in
        let formals2 =
          List.map
            (fun (name2, ty2) -> (name2, simple_subst name arg ty2))
            formals2
        in
        arg2 :: expose_args params_num (pos + 1) formals2 args2
    | _ -> args
  in
  match contract_conversions tm with
  | exception Exposure_exhausted -> tm
  | written ->
      match expose written with
      | exception Exposure_exhausted -> written
      | exposed ->
          let lifted = lifted_subterms written in
          if List.for_all (fun t -> List.mem t lifted) (lifted_subterms exposed)
          then exposed
          else written

(* The indices [indices] of the index telescope [index_formals] in [ctx],
   each at a position of [term_index_mask] exposed ([expose_index]), and
   all as written where the mask cannot be decided. *)
let expose_indices ctx index_formals indices =
  let mask =
    try term_index_mask ctx index_formals
    with e when Hammer_errors.recoverable e -> List.map (fun _ -> false) indices
  in
  List.map2
    (fun keep tm -> if keep then expose_index ctx tm else tm)
    mask indices

(* The one reader of constructor result indices.  With [Hammer IndexTerms]
   set, the declared type is split syntactically and its term indices
   exposed ([expose_indices]); otherwise, or when it cannot be split, it is
   evaluated by [Coq_typing.destruct_type_app]. *)
let read_constructor_afresh cname =
  let evaluated () =
    let (head, args, fields) =
      Coq_typing.destruct_type_app (coqdef_type (constructor_def cname))
    in
    { result_head = head; result_exposed = args; result_fields = fields }
  in
  if not !opt_index_terms then
    evaluated ()
  else
    match split_constructor cname with
    | Some (indname, (_, params_num, ind_ty, _), args, fields) ->
        begin match split_arity (List.length args) ind_ty with
        | None -> evaluated ()
        | Some formals ->
            let ctx = List.rev fields in
            let params = Hhlib.take params_num args in
            let indices = Hhlib.drop params_num args in
            let exposed =
              expose_indices ctx
                (index_formals_of formals params params_num) indices
            in
            { result_head = Const indname; result_exposed = params @ exposed;
              result_fields = fields }
        end
    | None ->
        evaluated ()

(* [read_constructor_afresh], made once per constructor: a reading depends
   on nothing but the declarations it reads from [Defhash] and the options.
   The options change only where [clear] runs, and within a translation
   [Defhash] gains only the freshly named lifts, which no constructor type
   or definition it unfolds can mention.  Every later call gets a copy with
   all its binders renamed ([refresh_bvars_again]), since the callers rely
   on binders that are globally fresh at every call ([ford_indices],
   [classify_tagged]).  A reading that raises, only for a missing or
   malformed declaration, is not kept. *)
let read_constructor cname =
  match Hashtbl.find_opt constructor_readings cname with
  | Some (fields_num, reading) ->
      let rec unpack n tm fields =
        match tm with
        | Prod (name, ty, body) when n > 0 ->
            unpack (n - 1) body ((name, ty) :: fields)
        | _ ->
            match flatten_app tm with
            | _, head :: exposed ->
                { result_head = head; result_exposed = exposed;
                  result_fields = List.rev fields }
            | _ -> assert false
      in
      unpack fields_num (refresh_bvars_again reading) []
  | None ->
      let result = read_constructor_afresh cname in
      Hashtbl.add constructor_readings cname
        (List.length result.result_fields,
         mk_long_prod result.result_fields
           (mk_long_app (Const "$reading")
              (result.result_head :: result.result_exposed)));
      result

let read_occurrence ctx index_formals indices =
  if !opt_index_terms then expose_indices ctx index_formals indices
  else indices

let constructor_index_data params params_num cname =
  let result = read_constructor cname in
  let cargs = result.result_fields in
  let param_formals = Hhlib.take params_num cargs in
  let instantiate_params tm = subst_params param_formals params tm in
  let patterns =
    match result.result_head with
    | Equal (_, rhs) -> [rhs]
    | _ -> Hhlib.drop params_num result.result_exposed
  in
  let args =
    List.map
      (fun (name, ty) -> (name, instantiate_params ty))
      (Hhlib.drop params_num cargs)
  in
  (List.map instantiate_params patterns, args)

let occurrence_indices indname ty =
  match indname = Hhutils.lib_ref_name "core.eq.type", ty with
  | true, Equal (_, rhs) -> Some [rhs]
  | _ ->
    match get_inductive indname with
    | Some (_, params_num, ind_ty, _) when telescope_length ind_ty <= params_num ->
        (* An index-free family is not required to expose its inductive, and
           must not be: outside a case predicate [Coq_convert] lowers the
           logical inductives to the FOL formers [$True], [$False], [&] and
           [|], and a scrutinee typed by one of them is no longer an
           application of the inductive in any syntactic sense.  It has no
           index either way, so the empty index list is the whole answer. *)
        Some []
    | Some _ ->
        begin match saturated_occurrence ty with
        | Some (name, _, indices) when name = indname -> Some indices
        | _ -> None
        end
    | None -> None

let occurrence_indexing ctx indname ty index_formals =
  Option.bind (occurrence_indices indname ty)
    (fun indices ->
       let index_formals = Lazy.force index_formals in
       try Some (indices, informative_index_mask ctx index_formals)
       with e when Hammer_errors.recoverable e -> None)

let arg_at infos idx =
  try Some (List.find (fun info -> info.arg_index = idx) infos) with Not_found -> None

(* Letouzey's non-recursive-carrier condition applies to the whole inductive
   dependency graph, not just direct self references.  Serialized declarations
   do not retain mutual-block metadata, so follow inductive occurrences through
   constructor telescopes.  The visited set also makes ordinary recursive
   carriers such as [nat] terminate without being mistaken for a cycle back to
   the refinement currently being classified. *)
let rec carrier_reaches_inductive target visited ty =
  if term_mentions_const [target] ty then
    true
  else
    match flatten_app ty with
    | Const name, args ->
       List.exists (carrier_reaches_inductive target visited) args ||
       if List.mem name visited then
         false
       else
         begin match get_inductive name with
         | None -> false
         | Some (constrs, params_num, _, _) ->
            let params = Hhlib.take params_num args in
            List.exists
              (fun cname ->
                 try
                   let (_, _, cargs) =
                     Coq_typing.destruct_type_app (coqdef_type (Defhash.find cname))
                   in
                   let cparams = Hhlib.take params_num cargs in
                   List.exists
                     (fun (_, field_ty) ->
                        let field_ty =
                          if List.length params = params_num then
                            subst_params cparams params field_ty
                          else
                            field_ty
                        in
                        carrier_reaches_inductive target (name :: visited) field_ty)
                     (Hhlib.drop params_num cargs)
                 with e when Hammer_errors.recoverable e ->
                   (* A malformed or unavailable telescope cannot justify
                      refinement collapse. *)
                   true)
              constrs
         end
    | _ ->
       match ty with
       | Var _ | Const _ | SortProp | SortSet | SortType | IndType _ -> false
       | App (x, y) | Equal (x, y) ->
          carrier_reaches_inductive target visited x ||
          carrier_reaches_inductive target visited y
       | Lam (_, ty, body) | Prod (_, ty, body) | Quant (_, (_, ty, body)) ->
          carrier_reaches_inductive target visited ty ||
          carrier_reaches_inductive target visited body
       | Let (value, (_, ty, body)) ->
          carrier_reaches_inductive target visited value ||
          carrier_reaches_inductive target visited ty ||
          carrier_reaches_inductive target visited body
       | Case (_, matched, return_ty, raw_return_ty, _, branches) ->
          carrier_reaches_inductive target visited matched ||
          carrier_reaches_inductive target visited return_ty ||
          carrier_reaches_inductive target visited raw_return_ty ||
          List.exists
            (fun (_, branch) -> carrier_reaches_inductive target visited branch)
            branches
       | Cast (term, ty) ->
          carrier_reaches_inductive target visited term ||
          carrier_reaches_inductive target visited ty
       | Fix (_, _, _, _, types, bodies) ->
          List.exists (carrier_reaches_inductive target visited) types ||
          List.exists (carrier_reaches_inductive target visited) bodies

let is_solved ctor info =
  List.exists (fun (arg_idx, _) -> arg_idx = info.arg_index) ctor.ctor_solved

let residual_informative ctor =
  List.filter
    (fun info -> not info.arg_is_prop && not (is_solved ctor info))
    ctor.ctor_args

let solved_names ctor =
  List.fold_right
    (fun (arg_idx, index_pos) acc ->
       match arg_at ctor.ctor_args arg_idx with
       | Some info -> (info.arg_name, index_pos) :: acc
       | None -> raise Not_classifiable)
    ctor.ctor_solved []

let validate_subset indname ctor carrier_idx prop_indices =
  let infos = ctor.ctor_args in
  let no_erased_payload_dependencies prop_args =
    let prop_names = List.map fst prop_args in
    List.for_all
      (fun (name, ty) ->
         List.for_all
           (fun prop_name -> prop_name = name || not (var_occurs prop_name ty))
           prop_names)
      prop_args
  in
  (* Refinement collapse exposes the erased carrier itself in place of the
     carrier binder, so every remaining proof payload has to stay a proposition
     once the carrier is replaced by a value of the subset type.  A proof field
     whose type applies the carrier in head position (as in a dependent record
     [{ P : A -> Prop & forall x, P x }], where the "carrier" is really a
     predicate the proof asserts) loses its propositional target under that
     substitution: the subset value is not a predicate and cannot head a Prop.
     Such an inductive is a genuine dependent pair, not a subset, so it stays on
     the ordinary (sound) path.  A carrier occurring only as an *argument* of a
     separate predicate (the ordinary [sig]/[{x | P x}] shape) is unaffected. *)
  let carrier_heads_a_proof carrier_name prop_args =
    let rec strip = function
      | Prod(_, _, body) -> strip body
      | ty -> ty
    in
    List.exists
      (fun (_, ty) ->
         match fst (flatten_app (strip ty)) with
         | Var v -> v = carrier_name
         | _ -> false)
      prop_args
  in
  match arg_at infos carrier_idx with
  | Some carrier when residual_informative ctor = [carrier] &&
                       not (is_sort carrier.arg_ty) &&
                       not (carrier_reaches_inductive indname [indname] carrier.arg_ty) ->
      let prop_args =
        List.fold_right
          (fun idx acc ->
             match arg_at infos idx with
             | Some info when info.arg_is_prop -> (info.arg_name, info.arg_ty) :: acc
             | _ -> acc)
          prop_indices []
      in
      if List.length prop_args = List.length prop_indices && prop_args <> [] &&
         no_erased_payload_dependencies prop_args &&
         not (carrier_heads_a_proof carrier.arg_name prop_args) &&
         List.for_all
           (fun (prop_name, _) -> not (var_occurs prop_name carrier.arg_ty))
           prop_args
      then
        CSubset {
          carrier_idx;
          carrier_name = carrier.arg_name;
          subset_args =
            List.map (fun info -> (info.arg_name, info.arg_ty)) ctor.ctor_args;
          prop_args;
          solved = solved_names ctor;
          index_eqs = ctor.ctor_eqs;
          index_formals = ctor.ctor_index_formals;
        }
      else
        CRegular
  | _ -> CRegular

let validate_enum ctor_infos ctor_prop_indices =
  let find_ctor name =
    try Some (List.find (fun info -> info.ctor_name = name) ctor_infos) with Not_found -> None
  in
  let one_ctor (name, prop_indices) =
    match find_ctor name with
    | None -> None
    | Some ctor ->
        let prop_tys =
          List.fold_right
            (fun idx acc ->
               match arg_at ctor.ctor_args idx with
               | Some info when info.arg_is_prop -> info.arg_ty :: acc
               | _ -> acc)
            prop_indices []
        in
        let local_arg_names = List.map (fun info -> info.arg_name) ctor.ctor_args in
        if List.length prop_tys = List.length prop_indices &&
           residual_informative ctor = [] &&
           List.for_all
             (fun prop_ty ->
                List.for_all
                  (fun arg_name -> not (var_occurs arg_name prop_ty))
                  local_arg_names)
             prop_tys
        then
          Some {
            enum_name = name;
            enum_args =
              List.map (fun info -> (info.arg_name, info.arg_ty)) ctor.ctor_args;
            enum_payloads =
              List.map2 (fun idx ty ->
                  match arg_at ctor.ctor_args idx with
                  | Some info -> (info.arg_name, ty)
                  | None -> raise Not_classifiable)
                prop_indices prop_tys;
            enum_solved = solved_names ctor;
            enum_index_eqs = ctor.ctor_eqs;
          }
        else
          None
  in
  let rec collect acc = function
    | [] -> Some (List.rev acc)
    | h :: t ->
        begin match one_ctor h with
        | Some c -> collect (c :: acc) t
        | None -> None
        end
  in
  match collect [] ctor_prop_indices, ctor_infos with
  | Some enum_constructors, ctor :: _ ->
      CEnum {
        enum_constructors;
        enum_index_formals = ctor.ctor_index_formals;
      }
  | _ -> CRegular

let instantiate_class indname ctor_infos = function
  | MEmpty -> CEmpty
  | MPropSingleton ->
      begin match ctor_infos with
      | [_] -> CPropSingleton
      | _ -> CRegular
      end
  | MSubset (carrier_idx, prop_indices) ->
      begin match ctor_infos with
      | [ctor] -> validate_subset indname ctor carrier_idx prop_indices
      | _ -> CRegular
      end
  | MEnum ctor_prop_indices -> validate_enum ctor_infos ctor_prop_indices
  | MRegular -> CRegular

let constructor_fields_depend_on_params params_num cname =
  try
    let (_, _, cargs) =
      Coq_typing.destruct_type_app (coqdef_type (Defhash.find cname))
    in
    let param_names = List.map fst (Hhlib.take params_num cargs) in
    List.exists
      (fun (_, ty) -> List.exists (fun name -> var_occurs name ty) param_names)
      (Hhlib.drop params_num cargs)
  with e when Hammer_errors.recoverable e ->
    true

let classify_shape is_prop_ind has_indices ctor_infos =
  (* Singleton proof matches can be erased, and refinement/enum occurrences
     can be expanded from their residual informative arguments.  Solved
     constructor arguments remain in the retained telescope but are not
     residual data.  Anything not recognized stays on the ordinary path for
     totality. *)
  let prop_indices ctor =
    List.fold_right
      (fun info acc -> if info.arg_is_prop then info.arg_index :: acc else acc)
      ctor.ctor_args []
  in
  match ctor_infos with
  | [] -> MEmpty
  | [ctor] when is_prop_ind && List.for_all (fun info -> info.arg_is_prop) ctor.ctor_args ->
      MPropSingleton
  | _ when has_indices && not opt_dependent_types -> MRegular
  | _ when is_prop_ind -> MRegular
  | [ctor] ->
      let informative = residual_informative ctor in
      let prop_args = prop_indices ctor in
      begin match informative, prop_args with
      | [carrier], _ :: _ ->
          MSubset (carrier.arg_index, prop_args)
      | [], _ ->
          MEnum [ctor.ctor_name, prop_args]
      | _ -> MRegular
      end
  | _ ->
      if List.for_all (fun ctor -> residual_informative ctor = []) ctor_infos then
        MEnum (List.map (fun ctor -> (ctor.ctor_name, prop_indices ctor)) ctor_infos)
      else
        MRegular

let constructor_info ctx params params_num index_formals cname =
  let patterns, args =
    constructor_index_data params params_num cname
  in
  let mask =
    try informative_index_mask ctx index_formals
    with e when Hammer_errors.recoverable e -> raise Not_classifiable
  in
  (* [ford_indices] stops with the shortest of its three lists; a declaration
     whose result-index patterns do not align with its own index telescope is
     malformed and must not be classified from the prefix that does align. *)
  if List.length patterns <> List.length index_formals then
    raise Not_classifiable;
  let fording = ford_indices mask (mk_vars index_formals) args patterns in
  let eqs = fording.ford_eqs in
  let apply_solved =
    simple_substs
      (List.map (fun s -> (s.ford_arg, s.ford_value)) fording.ford_solved)
  in
  let args = List.map (fun (name, ty) -> (name, apply_solved ty)) args in
  let rec collect arg_ctx idx acc = function
    | [] -> List.rev acc
    | (name, ty) :: args2 ->
        let ty = simpl ty in
        let is_prop = check_prop arg_ctx ty in
        let info = { arg_index = idx; arg_name = name; arg_ty = ty; arg_is_prop = is_prop } in
        collect ((name, ty) :: arg_ctx) (idx + 1) (info :: acc) args2
  in
  let ctor_args = collect (List.rev index_formals @ ctx) 0 [] args in
  let rec erase_proofs substitutions eqs = function
    | [] -> eqs
    | info :: infos ->
        let ty = simple_substs substitutions info.arg_ty in
        if info.arg_is_prop then
          (* [destruct_type_app] globally refreshes the binders in the patterns
             and constructor telescope returned by [constructor_index_data], and
             the index formals are globally fresh too.  Consequently [ty] has no
             free name that a residual pattern binder can capture.  Preserve
             that invariant and build the analytical proof cast directly:
             [mk_proof_cast] would refresh already-safe binders and perturb the
             global fresh-name stream merely by classifying metadata. *)
          let value = Cast (Const "$Proof", ty) in
          let eqs =
            List.map (fun (pos, tm) -> (pos, simple_subst info.arg_name value tm)) eqs
          in
          erase_proofs ((info.arg_name, value) :: substitutions) eqs infos
        else
          erase_proofs substitutions eqs infos
  in
  let ctor_solved =
    List.map
      (fun solved -> (solved.ford_arg_index, solved.ford_index_pos))
      fording.ford_solved
  in
  let proof_occurs =
    List.exists
      (fun info ->
         info.arg_is_prop &&
         List.exists (fun (_, tm) -> var_occurs info.arg_name tm) eqs)
      ctor_args
  in
  {
    ctor_name = cname;
    ctor_args;
    ctor_solved;
    ctor_eqs = if proof_occurs then erase_proofs [] eqs ctor_args else eqs;
    ctor_index_formals = index_formals;
  }

(* The memo key of an occurrence, from its already truncated parameters. *)
let occurrence_key ctx indname params =
  (indname, params, context_slice ctx params)

(* The declaration of the instance [indname params] that [classify] keys and
   classifies, with [params] truncated to the declared parameters, or [None]
   for an instance it leaves on the ordinary path. *)
let classifiable_instance indname params =
  match get_inductive indname with
  | None -> None
  | Some (_, params_num, _, _) when List.length params < params_num ->
      (* A partially applied inductive is not a classifiable instance: its
         parameters are not all determined, so [constructor_info] could not
         substitute them and [check_prop] would be handed unbound formals.
         Such occurrences stay on the status-quo path. *)
      None
  | Some (constrs, _, _, _) when not (complete_inductive constrs) ->
      (* There is then no complete set of telescopes to classify, and an
         occurrence outside a match must not be turned into the
         missing-declaration error the case path reports. *)
      None
  | Some (constrs, params_num, ind_ty, ind_sort) ->
      Some (constrs, params_num, ind_ty, ind_sort, Hhlib.take params_num params)

(* Whether the family of a [classifiable_instance] has indices, and the data
   of each of its constructors at the occurrence. *)
let constructor_infos ctx (constrs, params_num, ind_ty, _, params) =
  let all_formals = Coq_typing.get_type_args ind_ty in
  let index_formals = index_formals_of all_formals params params_num in
  (List.length all_formals > params_num,
   List.map
     (constructor_info ctx params params_num index_formals)
     constrs)

(* The class of a [classifiable_instance] of [shape], rebuilt against the
   [constructor_infos] of the occurrence. *)
let occurrence_class indname (constrs, params_num, _, _, _)
    (has_indices, ctor_infos) shape =
  let cls = instantiate_class indname ctor_infos shape in
  (* Occurrence-level subset collapse must agree with the declaration
     axioms.  Parameter-dependent declarations cannot be classified
     uniformly (a parameter may later be instantiated by [Prop]), so
     [is_subset_decl] retains constructor injectivity.  For an indexed
     subset that axiom also recovers solved indices from constructor
     equality; collapsing two constructor occurrences to the same
     carrier would therefore make distinct indices equal.  Keep these
     families regular at every occurrence. *)
  match cls with
  | CSubset _ when has_indices &&
                   List.exists
                     (constructor_fields_depend_on_params params_num)
                     constrs ->
      CRegular
  | _ -> cls

type class_tag = TEmpty | TPropSingleton | TSubset | TEnum | TRegular

let class_tag = function
  | CEmpty -> TEmpty
  | CPropSingleton -> TPropSingleton
  | CSubset _ -> TSubset
  | CEnum _ -> TEnum
  | CRegular -> TRegular

(* The memo answers the tag of a key, and with it every class but [CSubset]
   and [CEnum], whose record is rebuilt only where it is forced.  The record
   is not memoized: it escapes into emitted terms -- guard expansion
   substitutes through [subset_args] and instantiates [enum_args] into
   constructor tags -- and its binders are globally fresh per
   classification, which nested guards over one formula rely on.  (The
   [constructor_formals_hash] of [Transl_case] caches such a telescope, but
   only [Coq_typing.check_prop] ever reads it and nothing from it reaches an
   axiom.)  Returning one record twice would put the same binder names in
   two places of one formula. *)
let classify_tagged ctx indname params =
  let regular = (TRegular, Lazy.from_val CRegular) in
  try
    match classifiable_instance indname params with
    | None -> regular
    | Some ((_, _, ind_ty, ind_sort, params) as instance) ->
        let key = occurrence_key ctx indname params in
        let rebuilt shape =
          lazy (try
                  occurrence_class indname instance
                    (constructor_infos ctx instance) shape
                with Not_classifiable | Failure _ -> CRegular)
        in
        (* Destructing the constructor telescopes is by far the expensive part
           of the classification, and [classify] runs at every occurrence of
           every premise type.  It is therefore reached only when the memo
           misses or when the recognized shape genuinely carries occurrence
           terms; the remaining shapes are decided from the declaration. *)
        begin match Hashtbl.find_opt memo key with
        | Some MRegular -> regular
        | Some MEmpty -> (TEmpty, Lazy.from_val CEmpty)
        | Some MPropSingleton -> (TPropSingleton, Lazy.from_val CPropSingleton)
        | Some (MSubset _ as shape) -> (TSubset, rebuilt shape)
        | Some (MEnum _ as shape) -> (TEnum, rebuilt shape)
        | None ->
            let (has_indices, ctor_infos) as infos =
              constructor_infos ctx instance
            in
            let shape =
              classify_shape (is_prop_inductive ind_sort ind_ty) has_indices
                ctor_infos
            in
            let cls = occurrence_class indname instance infos shape in
            Hashtbl.add memo key (if cls = CRegular then MRegular else shape);
            (class_tag cls, Lazy.from_val cls)
        end
  with Not_classifiable | Failure _ -> regular

let classify ctx indname params =
  Lazy.force (snd (classify_tagged ctx indname params))

(* [has_erasable_content] asks for nothing but this bit at every application
   node of every premise type, and discards the rest of the classification.
   Answering it from the memo is what keeps a [bool] or [sumbool] occurrence
   from rebuilding a constructor telescope per occurrence; only the first
   occurrence of a key runs the classification. *)
let is_erasable_instance ctx indname params =
  fst (classify_tagged ctx indname params) <> TRegular

(* Not a declaration invariant, and answered [false], where a constructor
   field mentions a parameter: a formal parameter can later be instantiated by
   a proposition or a proposition-valued family, which changes the
   proof/content masks of such fields.  Memoized by name, since
   [get_type_args] refreshes the formals, so that no two calls would share a
   key of [memo]. *)
let is_subset_decl indname =
  match Hashtbl.find_opt subset_decls indname with
  | Some answer -> answer
  | None ->
      let answer =
        match get_inductive indname with
        | Some (constrs, params_num, ind_ty, _)
             when not (List.exists
                         (constructor_fields_depend_on_params params_num)
                         constrs) ->
            begin try
              let formals =
                Hhlib.take params_num (Coq_typing.get_type_args ind_ty)
              in
              fst (classify_tagged (List.rev formals) indname
                     (mk_vars formals)) = TSubset
            with Failure _ -> false
            end
        | _ -> false
      in
      Hashtbl.add subset_decls indname answer;
      answer

(* The inductive is read from the name term of the constructor's source in
   [Defhash], which is never delayed, so that asking it does not force the
   conversion of the entry. *)
let ctor_inductive cname =
  match Option.bind (Defhash.source cname) Hh_term.constructor_inductive with
  | Some indname -> indname
  | None -> assert false

(* The types of the arguments [args] of the telescope [telescope], each
   instantiated with the arguments before it. *)
let argument_types telescope args =
  let rec hlp formals actuals acc telescope args =
    match telescope, args with
    | (name, ty) :: telescope', arg :: args' ->
        hlp ((name, ty) :: formals) (arg :: actuals)
          (subst_params formals actuals ty :: acc) telescope' args'
    | _ -> List.rev acc
  in
  hlp [] [] [] telescope args

(* Whether each argument of the types [types] in [ctx] is informative: its
   type is not a proposition.  [Not_classifiable] when that is not
   decided. *)
let mask_of_types ctx types =
  List.map (fun ty -> not (check_prop ctx ty)) types

(* Whether an informative argument of type [ty] stays informative at every
   instance of the variables [varying]: the conclusion of [ty], head-reduced
   as [reduce_head] reduces it, is a sort, a constant or a variable not in
   [varying]; or it is any other term (a stuck elimination, or one that the
   reduction could not finish) that mentions no variable of [varying].  A
   constructor pattern is read once, at the variables of [ctx], and the rule
   that states it applies at every instance of [varying]; where an
   informative field became a proof, the translation would drop it and the
   constructor's spine would no longer match the pattern.  So a field of
   type [A] with [A] in [varying] is rejected, as [A] may be a proposition
   at one instance and data at another, while one of type [list A] is
   data at every instance. *)
let informative_at_every_instance ~varying ty =
  let rec determined varying ty =
    let exhausted = ref false in
    match reduce_head ~exhausted ty with
    | Prod (name, _, body) ->
        determined (List.filter (fun x -> x <> name) varying) body
    | Cast (tm, _) -> determined varying tm
    | head ->
        let stays () = not (List.exists (fun x -> var_occurs x head) varying)
        in
        if !exhausted then stays () else
          match flatten_app head with
          | (SortProp | SortSet | SortType), [] | Const _, _ -> true
          | Var x, _ -> not (List.mem x varying)
          | _ -> stays ()
  in
  determined varying ty

let constructor_argument_mask ~varying ctx cname args =
  (* a constant that is no constructor is not split, which would refresh
     its binders *)
  if not (Defhash.mem cname && Coq_typing.is_constructor cname) then None
  else
    try
      match split_constructor cname with
      | Some (indname, (constrs, params_num, ind_ty, ind_sort), _, telescope)
           when List.compare_lengths args telescope = 0 &&
                not (is_prop_inductive ind_sort ind_ty) &&
                complete_inductive constrs ->
          begin match
            fst (classify_tagged ctx indname (Hhlib.take params_num args))
          with
          | TSubset | TPropSingleton | TEmpty -> None
          | TEnum | TRegular ->
              let types = argument_types telescope args in
              let mask = mask_of_types ctx types in
              if
                List.for_all2
                  (fun informative ty ->
                     not informative ||
                       informative_at_every_instance ~varying ty)
                  (Hhlib.drop params_num mask)
                  (Hhlib.drop params_num types)
              then
                Some (params_num, mask)
              else
                None
          end
      | _ -> None
    with Not_classifiable -> None

let family_argument_mask ctx family args =
  match get_inductive family with
  | Some (_, _, ind_ty, _) ->
      begin try
        if List.compare_lengths args (Coq_typing.get_type_args ind_ty) <> 0
        then None
        else
          Option.map
            (fun formals -> mask_of_types ctx (argument_types formals args))
            (split_arity (List.length args) ind_ty)
      with Not_classifiable -> None
      end
  | None -> None

(* Whether no reduction of Rocq unfolds the constant or the hypothesis [name].
   The value of another one may be missing from [Defhash]. *)
let is_irreducible name =
  match Nametab.global_of_path (Libnames.path_of_string name) with
  | Names.GlobRef.ConstRef c ->
      begin match (Environ.lookup_constant c (Global.env ())).const_body with
      | Declarations.(Undef _ | OpaqueDef _ | Primitive _) -> true
      | _ -> false
      end
  | _ | exception Not_found ->
      (* Only a hypothesis of the goal is a [$Const] here, not the variable of a
         section, which may have a value that [Defhash] lacks. *)
      match Defhash.source name with
      | Some (Comb(Id "$Const", _), opaque, _, _, _) -> opaque
      | _ -> false

let argument_telescope name =
  match Hashtbl.find_opt telescopes name with
  | Some telescope -> telescope
  | None ->
      let telescope =
        Option.map
          (fun def ->
             let (target, formals) = Coq_typing.destruct_type (coqdef_type def) in
             formals @ [("", target)])
          (Coq_typing.find_def name)
      in
      Hashtbl.add telescopes name telescope;
      telescope

(* The kernel declaration of the mutual block of the inductive [indname]. *)
let kernel_block indname =
  let (mind, _) = Hhutils.get_inductive indname in
  (mind, Environ.lookup_mind mind (Global.env ()))

(* Whether the parameter [i] of the inductive [indname] occurs in the type of an
   argument of a constructor of the block, other than as a parameter of one of
   the inductives of the block. *)
let is_relevant_parameter indname i =
  let (_, mib) = kernel_block indname in
  let params_num = mib.Declarations.mind_nparams in
  (* [k] is the number of the binders passed *)
  let rec occurs k t =
    match Constr.kind t with
    | Constr.Rel n -> n = k - i
    | Constr.App (f, args) when Constr.isRel f && Constr.destRel f > k ->
       List.exists (occurs k) (Hhlib.drop params_num (Array.to_list args))
    | _ ->
       Constr.fold_constr_with_binders succ
         (fun k found t -> found || occurs k t) k false t
  in
  let rec in_arguments k t =
    match Constr.kind t with
    | Constr.Prod (_, ty, t) ->
       k >= params_num && occurs k ty || in_arguments (k + 1) t
    | Constr.LetIn _ -> true
    | _ -> false
  in
  Array.exists
    (fun mip -> Array.exists (in_arguments 0) mip.Declarations.mind_user_lc)
    mib.mind_packets

(* Whether a term of type [ty] in [ctx] is certainly neither a proof nor an
   element of a subset, nor a function that takes or returns one. *)
let rec is_plain_data ctx ty =
  match Hashtbl.find_opt plain_types (ctx, ty) with
  | Some plain -> plain
  | None ->
      let plain = compute_plain_data ctx ty in
      Hashtbl.add plain_types (ctx, ty) plain;
      plain

and compute_plain_data ctx ty =
  let exhausted = ref false in
  match flatten_app (reduce_head ~exhausted ty) with
  | _ when !exhausted -> false
  | (SortProp | SortSet | SortType), [] -> true
  | Var name, [] ->
      begin match List.assoc_opt name ctx with
      | Some (SortSet | SortType) -> true
      | _ -> false
      end
  | Prod (_, domain, codomain), [] ->
      is_plain_data ctx domain && is_plain_data ctx codomain
  | (Const c as head), args when Option.has_some (Defhash.source c) ->
      not (check_prop ctx (mk_long_app head args)) &&
        begin match get_inductive c with
        | Some (_, params_num, _, _) ->
            are_plain_parameters ctx ~is_relevant:(is_relevant_parameter c) c
              (Hhlib.take params_num args)
            && fst (classify_tagged ctx c args) <> TSubset
        | None -> is_irreducible c
        end
  | _ -> false

(* Whether the first arguments [args] of the inductive or constructor [c]
   leave no doubt what the type with these parameters is.  An inductive with a
   proposition as a parameter may be a proposition itself, as [True * True] is by
   template polymorphism.  One with a family or a value as a parameter may be a
   subset at another form of it, unless the value has only one form: it is made
   of constructors and literals.  A value that is not relevant to the type may
   be any. *)
and are_plain_parameters ctx ?(is_relevant = fun _ -> true) c args =
  match argument_telescope c with
  | Some telescope ->
      List.combine (argument_types telescope args) args
      |> CList.for_all_i
           (fun i (ty, arg) ->
              if is_sort ty then
                is_plain_data ctx arg
              else
                is_plain_data ctx ty &&
                  (not (is_relevant i) ||
                     match flatten_app arg with
                     | Const c, args when Coq_typing.is_constructor c ->
                         are_plain_parameters ctx c args
                     | Const c, [] ->
                         Option.has_some (Coq_convert.literal_value c)
                     | _ -> false))
           0
  | None -> false

let keeps_arguments ctx name args =
  match argument_telescope name with
  | Some telescope ->
      begin try
        (* the types of the arguments and of what follows them *)
        let types = argument_types telescope (args @ [Const "$Proof"]) in
        List.compare_lengths types args > 0
        && List.for_all (is_plain_data ctx) types
      with Not_classifiable -> false
      end
  | None -> args = [] && not (Defhash.mem name)

let mutual_block indname =
  let (mind, mib) = kernel_block indname in
  List.init (Array.length mib.Declarations.mind_packets)
    (fun k -> Hhutils.get_ind_name (mind, k))

let finite_inductive indname =
  Defhash.mem indname &&
    (snd (kernel_block indname)).Declarations.mind_finite
    <> Declarations.CoFinite

(* The retained telescope of a classified constructor refers to every solved
   argument through the index formal that fords it, which only a consumer
   holding the occurrence's indices can instantiate.  A consumer holding the
   constructor's own arguments instead -- a constructor application rather than
   a typing occurrence -- needs the ordinary telescope back, with each such
   formal restored to the argument it stands for. *)
let unford_telescope index_formals solved args =
  let substitutions =
    List.map
      (fun (arg_name, index_pos) ->
         (fst (List.nth index_formals index_pos), Var arg_name))
      solved
  in
  List.map (fun (name, ty) -> (name, simple_substs substitutions ty)) args

let rec has_erasable_content ctx tm =
  let classifies_here =
    match flatten_app tm with
    | Const indname, args -> is_erasable_instance ctx indname args
    | _ -> false
  in
  classifies_here ||
  match tm with
  | Var _ | Const _ | SortProp | SortSet | SortType -> false
  | App (x, y) -> has_erasable_content ctx x || has_erasable_content ctx y
  | Lam (name, ty, body) | Prod (name, ty, body) | Quant (_, (name, ty, body)) ->
      has_erasable_content ctx ty || has_erasable_content ((name, ty) :: ctx) body
  | Let (value, (name, ty, body)) ->
      has_erasable_content ctx value || has_erasable_content ctx ty ||
      has_erasable_content ((name, ty) :: ctx) body
  | Case (_, matched_term, return_type, _, _, branches) ->
      has_erasable_content ctx matched_term || has_erasable_content ctx return_type ||
      List.exists (fun (_, branch) -> has_erasable_content ctx branch) branches
  | Cast (term, ty) -> has_erasable_content ctx term || has_erasable_content ctx ty
  | Fix (_, _, _, _, types, bodies) ->
      List.exists (has_erasable_content ctx) types || List.exists (has_erasable_content ctx) bodies
  | IndType _ -> false
  | Equal (x, y) -> has_erasable_content ctx x || has_erasable_content ctx y
