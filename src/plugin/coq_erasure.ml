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

type memo_entry = {
  memo_shape : memo_class;
  (** The declaration-level shape, which the recognized occurrence data is
      rebuilt against. *)
  memo_erasable : bool;
  (** [is_erasable_class] of the validated verdict this key produced.  A false
      bit is the whole answer -- the verdict was [CRegular] -- and it is not
      implied by the shape: [occurrence_class] demotes an [MSubset] to
      [CRegular] for a parameter-dependent indexed family, and
      [bounded_class] an [MSubset] or an [MEnum] whose guard expansion is
      cyclic or over its budget. *)
}

(* The verdict of the walk of [bounded_class] over the expansion of a guard. *)
type expansion_verdict =
  | Expansion_bounded
  | Expansion_cyclic
  | Expansion_over_budget

(* Keyed on the occurrence itself -- the inductive, its actual parameters and
   the context slice those parameters are typed in -- so that the shape can be
   looked up before any constructor telescope is destructed.  The shapes
   carrying no occurrence-specific data, and every key whose verdict was
   [CRegular], are then answered from the key alone.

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
      ((string * coqterm list * (string * coqterm) list), memo_entry) Hashtbl.t =
  Hashtbl.create 257

(* The verdicts of [bounded_class], keyed on the canonical form of the
   instance in its context slice ([expansion_key]), so that an instance is
   walked, and its verdict logged, once per [Defhash] population whatever the
   names of its binders.  The walk reads [Defhash] as the classification does,
   so the table is cleared with the memo. *)
let expansion_verdicts : (coqcontext * coqterm, expansion_verdict) Hashtbl.t =
  Hashtbl.create 257

let clear () =
  Hashtbl.clear memo;
  Hashtbl.clear expansion_verdicts

exception Not_classifiable

let check_prop ctx ty =
  try Coq_typing.check_prop ctx ty with _ -> raise Not_classifiable

let get_inductive name =
  if Defhash.mem name then
    match Defhash.find name with
    | (_, IndType(_, constrs, params_num), ind_ty, ind_sort) ->
        Some (constrs, params_num, ind_ty, ind_sort)
    | _ -> None
  else
    None

(* Premise selection can omit a constructor independently of its inductive, so
   this lookup fails on well-formed input.  Report it the way the case path
   always did, instead of letting the bare [Failure] surface as an unexplained
   internal bug. *)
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

(* For every position of an index telescope, whether the index there is a
   term: its type is neither a proposition nor a sort.  It refines
   [informative_index_mask], which holds a position informative when its
   type is not a proposition, so that a position whose type is a sort, an
   index that is a type, is informative there and not here. *)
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
  let unfold name =
    try Some (coqdef_value (Defhash.find name)) with Failure _ -> None
  in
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

(* The reader of constructor result indices *)

type fixpoint_siblings = string -> string option list

type constructor_result = {
  result_head : coqterm;
  result_exposed : coqterm list;
  result_fields : (string * coqterm) list;
}

(* The term convertible to the block that [folded] reduces to, taken at its
   component [m]: [folded] is a definition [c] applied to as many arguments
   as its value [fun xs => fix ...] abstracts, and [siblings c] has the
   constant [s] at [m], which is then applied to the same arguments.  The
   value is that of [Defhash], the one [whnf_head] unfolded; [siblings]
   accepted [s] by comparing the raw definitions. *)
let sibling_term siblings folded m =
  match flatten_app folded with
  | Const c, args ->
      begin match siblings c with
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
          (try block 0 (coqdef_value (Defhash.find c)) with Failure _ -> None)
      end
  | _ -> None

(* The declared type of the constructor [cname] split syntactically, when what
   remains after its telescope is an application of its own inductive: that
   inductive, its number of parameters and arity, the arguments of the result
   and the telescope.  One [refresh_bvars] makes every binder of the declared
   type globally fresh, in the name shape [var_<name>_<id>] that the
   evaluation of [Coq_typing.destruct_type_app] gives too; the telescope is
   then peeled as written, without evaluating it.  A [let] is substituted
   with [simple_subst], which the fresh binders make capture-free, and a cast
   is dropped, as the evaluation does. *)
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
      | Some (constrs, params_num, ind_ty, _) when List.mem cname constrs ->
          Some (indname, params_num, ind_ty, args, fields)
      | _ -> None
      end
  | _ -> None

(* The first [n] binders of the arity [ty] of an inductive, split as
   [split_constructor] splits a constructor's type: one [refresh_bvars], then
   each product is peeled as written, and only a type that is not yet a
   product is head-reduced, under [opt_whnf_budget], so that no domain is
   evaluated.  [None] when [n] products cannot be reached. *)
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

(* Whether a position of type [ty] in [ctx] holds a term: its type is neither
   a proposition nor a sort, the verdict of [term_index_mask].  A type
   [check_prop] cannot decide holds none. *)
let is_term_position ctx ty =
  (try not (Coq_typing.check_prop ctx ty) with _ -> false) && not (is_sort ty)

(* Whether the translation lifts the term [tm] itself, at a term position, to
   a symbol of its own: an abstraction to [$_lam_], a case to [$_case_], a
   fixpoint to [$_fix_], a cast to [$_cast_], a let to [$_let_], a product to
   [$_type_] or, as a proposition, to [$_prop_], and a formula -- a
   connective, a quantifier, an equation -- to [$_prop_]; a cast of [$Proof]
   is the proof itself.  These are the forms [Coq_transl.convert] and
   [Coq_transl.convert_term] send to a lifting, and a form lifted there is
   added here: the exposure tests no other. *)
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

(* [tm] with the lets and casts of its application spine contracted, the
   conversions that cost nothing: a let is zeta-reduced and a cast, the
   identity, is dropped, where the translation would lift either to a symbol
   of its own.  A form under another binder is lifted whole with it.  A
   zeta-reduction whose result could exceed [exposure_limit] nodes -- the
   variable may occur many times -- raises [Exposure_exhausted]. *)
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

(* [expose_index siblings ctx tm] is the result index [tm], typed in the
   constructor's telescope [ctx], with its constructor heads exposed.  The
   index as written is first [tm] with its conversions contracted, or [tm]
   itself when the contraction exceeds the limit.  Each term met is
   contracted, then head-reduced, refolding named fixpoints, under its own
   [opt_whnf_budget]: a variable is returned; a saturated application of a
   constructor keeps its head, has its parameters and its arguments at other
   than term positions contracted, and its other arguments exposed in turn;
   anything else is returned as it was before the reduction.  The fields,
   parameters and arity of a constructor come from its declaration, split as
   written, so that no declared result is evaluated to read a head.  The
   exposure is all or nothing: when a reduction runs out of fuel, when more
   than [exposure_limit] nodes are visited, or when the exposed term has a
   lifted subterm that the index as written lacks -- an abstraction or a case
   that an unfolding produced, a component of a block that has no sibling
   constant, a fixpoint hidden in another definition -- the index as written
   is returned whole.  The translation of the exposed index thus lifts no
   form that the translation of the index as written does not lift. *)
let expose_index siblings ctx tm =
  let nodes = ref 0 in
  let rec expose tm =
    incr nodes;
    if !nodes > exposure_limit then raise Exposure_exhausted;
    let tm = contract_conversions tm in
    let exhausted = ref false in
    let head =
      reduce_head ~refold:true ~sibling:(sibling_term siblings) ~exhausted tm
    in
    if !exhausted then raise Exposure_exhausted;
    match flatten_app head with
    | Var _, [] -> head
    | Const c, args when Coq_typing.is_constructor c ->
        begin match split_constructor c with
        | Some (_, params_num, _, _, formals)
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
let expose_indices siblings ctx index_formals indices =
  let mask =
    try term_index_mask ctx index_formals
    with _ -> List.map (fun _ -> false) indices
  in
  List.map2
    (fun keep tm -> if keep then expose_index siblings ctx tm else tm)
    mask indices

let read_constructor ~siblings cname =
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
    | Some (indname, params_num, ind_ty, args, fields) ->
        begin match split_arity (List.length args) ind_ty with
        | None -> evaluated ()
        | Some formals ->
            let ctx = List.rev fields in
            let params = Hhlib.take params_num args in
            let indices = Hhlib.drop params_num args in
            let exposed =
              expose_indices siblings ctx
                (index_formals_of formals params params_num) indices
            in
            { result_head = Const indname; result_exposed = params @ exposed;
              result_fields = fields }
        end
    | None ->
        evaluated ()

let read_occurrence ~siblings ctx index_formals indices =
  if !opt_index_terms then expose_indices siblings ctx index_formals indices
  else indices

let constructor_index_data ~siblings params params_num cname =
  let result = read_constructor ~siblings cname in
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
                 with _ ->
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
  with _ ->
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

let constructor_info ~siblings ctx params params_num index_formals cname =
  let patterns, args =
    constructor_index_data ~siblings params params_num cname
  in
  let mask =
    try informative_index_mask ctx index_formals
    with _ -> raise Not_classifiable
  in
  (* [ford_indices] stops with the shortest of its three lists; a declaration
     whose result-index patterns do not align with its own index telescope is
     malformed and must not be classified from the prefix that does align. *)
  if List.length patterns <> List.length index_formals then
    raise Not_classifiable;
  let fording = ford_indices mask (mk_vars index_formals) args patterns in
  let eqs = fording.ford_eqs in
  let apply_solved tm =
    List.fold_left
      (fun tm solved -> simple_subst solved.ford_arg solved.ford_value tm)
      tm fording.ford_solved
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
        let ty = List.fold_left (fun ty (name, value) -> simple_subst name value ty)
                   info.arg_ty substitutions
        in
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

let is_erasable_class = function
  | CRegular -> false
  | CEmpty | CPropSingleton | CSubset _ | CEnum _ -> true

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
  | Some (constrs, _, _, _) when not (List.for_all Defhash.mem constrs) ->
      (* Premise selection can omit a constructor independently of its
         inductive.  There is then no complete set of telescopes to classify,
         and an occurrence outside a match must not be turned into the
         missing-declaration error the case path reports. *)
      None
  | Some (constrs, params_num, ind_ty, ind_sort) ->
      Some (constrs, params_num, ind_ty, ind_sort, Hhlib.take params_num params)

(* The key [is_erasable_instance] may look up, or [None] when [classify] would
   not have keyed the occurrence at all, so that a lookup cannot answer for a
   key no classification ever filled. *)
let classifiable_key ctx indname params =
  match classifiable_instance indname params with
  | Some (_, _, _, _, params) -> Some (occurrence_key ctx indname params)
  | None -> None

(* Whether the family of a [classifiable_instance] has indices, and the data
   of each of its constructors at the occurrence. *)
let constructor_infos ~siblings ctx (constrs, params_num, ind_ty, _, params) =
  let all_formals = Coq_typing.get_type_args ind_ty in
  let index_formals = index_formals_of all_formals params params_num in
  (List.length all_formals > params_num,
   List.map
     (constructor_info ~siblings ctx params params_num index_formals)
     constrs)

(* The class of a [classifiable_instance] of [shape], rebuilt against the
   [constructor_infos] of the occurrence. *)
let occurrence_class indname (constrs, params_num, _, _, _)
    (has_indices, ctor_infos) shape =
  let cls = instantiate_class indname ctor_infos shape in
  (* Occurrence-level subset collapse must agree with the declaration
     axioms.  Parameter-dependent declarations cannot be classified
     uniformly (a parameter may later be instantiated by [Prop]), so
     [classify_decl] retains constructor injectivity.  For an indexed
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

(* The shape of a [classifiable_instance] and its class before the bounds on
   guard expansion. *)
let unbounded_class ~siblings ctx indname
    ((_, _, ind_ty, ind_sort, _) as instance) =
  let (has_indices, ctor_infos) as infos =
    constructor_infos ~siblings ctx instance
  in
  let shape =
    classify_shape (is_prop_inductive ind_sort ind_ty) has_indices ctor_infos
  in
  (shape, occurrence_class indname instance infos shape)

(* The class of the instance [indname params] in [ctx] before the bounds, or
   [CRegular] for one that is not a [classifiable_instance]. *)
let unbounded_occurrence_class ~siblings ctx indname params =
  match classifiable_instance indname params with
  | Some instance -> snd (unbounded_class ~siblings ctx indname instance)
  | None -> CRegular

(* The occurrence of an inductive instance at the type [ty] in [ctx] whose
   guard is expanded, with its declaration, parameters, indices and class,
   [class_of ctx indname params], or [None] for a type whose guard is the
   typing atom: one that is no [saturated_occurrence], or whose class is
   neither a subset, an enumeration nor empty.  An instance that cannot be
   classified -- its declaration or a telescope is unavailable, malformed or
   holds what the conversion does not support -- is not expanded either: any
   error is that answer but those [CErrors.noncritical] leaves to propagate,
   an interrupt, a timeout, an exhausted memory or stack, an anomaly, a
   failed assertion or match.  This
   is the one reading of an expanded guard, that of [Coq_transl.guard_leaf]
   with [classify] and that of [walk_expansion] with the class before the
   bounds. *)
let guard_occurrence class_of ctx ty =
  if opt_dependent_types then
    try
      match saturated_occurrence ty with
      | Some (indname, params, indices) ->
          begin match class_of ctx indname params with
          | (CSubset _ | CEnum _ | CEmpty) as cls ->
              Some (indname, params, indices, cls)
          | CPropSingleton | CRegular -> None
          end
      | None -> None
    with e when CErrors.noncritical e -> None
  else
    None

(* Whether the variable [name] of [ctx] is a proof, a variable whose type
   cannot be computed being none. *)
let is_proof_var ctx name =
  try Coq_typing.check_proof_var ctx name
  with e when CErrors.noncritical e -> false

(* Whether [Coq_transl.convert_term] converts [tm] in [ctx] to the erased
   proof [$Proof]: a proof variable, or an application of [eq_refl],
   [eq_trans], [eq_sym] or [JMeq_refl] to at least its parameters. *)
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

(* Whether [Coq_transl.convert_term] lifts [tm], in [ctx] and not
   [proof_like_after_erasure], to a [$_prop_] symbol of its own at each
   conversion: a connective, a negation, or a proposition that is not an
   application -- a quantifier, an equation, a product, a case, a cast, a
   let. *)
let lifts_proposition ctx tm =
  match tm with
  | Var _ | Const _ -> false
  | App (App (Const c, _), _) when is_bin_logop c -> true
  | App (Const "~", _) -> true
  | App _ -> false
  | _ -> Coq_typing.check_prop ctx tm

(* Whether the term [ty] may get a membership bridge, as far as its head
   tells: the switch is on and the head, as written, is an inductive type of
   objects, whose arity ends in [Set] or [Type].  A proposition is a formula,
   whose inhabitants are erased proofs, so no membership atom ranges over it.
   The candidates are the occurrences of such a type that
   [Coq_transl.convert] meets, in term position; the statement of a proof is
   not one, even when its head is such a type -- the type [wrap True] of a
   proof, a proposition by template polymorphism while the arity of [wrap]
   ends in [Type] -- since [Coq_transl.prop_to_formula] converts it as a
   formula, without the hook of [convert].  A type definition gets no bridge:
   its unfolding axiom states the equivalence of its membership and the guard
   at its body.  The head is read from its declaration before anything is
   reduced, so the cache of [Coq_transl.add_membership_bridge] is consulted
   for inductive types only and not at every application a translation
   meets. *)
let is_membership_candidate ty =
  !opt_membership_bridge &&
  match flatten_app ty with
  | Const c, _ ->
     begin match get_inductive c with
     | Some (_, _, ind_ty, _) -> Coq_typing.check_type_target_is_type ind_ty
     | None -> false
     end
  | _ -> false

(* Whether a variable of the context slice of [ty] in [ctx] stands for a type
   or a type family: its type has a sort as its target. *)
let slice_binds_type ctx ty =
  List.exists
    (fun (_, var_ty) -> Coq_typing.check_type_target_is_sort var_ty)
    (context_slice ctx [ty])

(* Whether the occurrence [ty] in [ctx] of an [is_membership_candidate] gets a
   membership bridge, when [occurrence] reads its expanded guard: the guard
   at [ty] is expanded ([Coq_transl.guard_leaf]), and no free variable of the
   occurrence stands for a type or a type family, that is, no variable of its
   context slice has a type whose target is a sort.  The class of an
   instance is decided in [ctx], which fixes the sort of such a variable:
   [wrap R] for [R : Prop] is an enumeration, since the field of [Wrap] is a
   proof there.  The bridge quantifies the variable over every object, and its
   typing atom is the one of every instance of the family, so it would speak
   for [wrap nat] as well, where [Wrap 0] and [Wrap 1] differ; a variable
   [A : Type] stands for a proposition too, by cumulativity.  A variable that
   is a term of a data type, such as [n] in [{m : nat | m < n}], does not
   decide the class, and the bridge is closed over it.  Even so, the
   occurrence gets no bridge when its bridge mints a lift that the cache does
   not share, which [Coq_transl.add_membership_bridge] tells by building
   it. *)
let has_membership_bridge occurrence ctx ty =
  not (slice_binds_type ctx ty) && occurrence ctx ty <> None

(* The proof variables of [ctx] that the case [tm] mentions, or [None] when
   its scrutinee is an erased proof.  [Coq_transl.case_occurrence_key] caches
   the lift of a case under the canonical form of the case in its context
   when this is [Some []], and under a key of its occurrence otherwise. *)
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

(* True only for a proposition whose formula rendering is `p(t)' for a
   Const-headed application `t': then, and only then, does the definitional
   equivalence have a genuine term on each side and may be duplicated as a
   term-level equation.  A logical connective, `$True'/`$False' or any head
   other than a constant (a quantifier, a lambda, a case, an equality, or a
   Var-headed diagonal like `Proper') renders as a compound formula, which is
   not a term. *)
let is_atomic_prop_body body =
  match flatten_app body with
  | (Const(c), _) -> not (is_logop c) && c <> "$True" && c <> "$False"
  | _ -> false

(* Whether the definition of a symbol by the proposition [body], stated by an
   equivalence, is also stated by an equation of terms: [body] is atomic and
   [opt_prop_def_term_eqs] is set. *)
let has_term_equation body = opt_prop_def_term_eqs && is_atomic_prop_body body

(* Whether the product [ty] in [ctx] is an arrow, which
   [Coq_transl.remove_type] translates as the application of [$_arrow] to its
   domain and codomain: it is not dependent and its domain is no
   proposition. *)
let is_arrow ctx ty =
  match ty with
  | Prod (vname, ty1, ty2) ->
      not (var_occurs vname ty2) && not (Coq_typing.check_prop ctx ty1)
  | _ -> false

(* Whether the return type [return_type] of a case in [ctx] has a
   proposition as its target, so that [Coq_transl.case_lifting] states the
   case by its two propositional bounds: the target is [Prop], a quantifier,
   an equality, an application of a connective of the standard library, or a
   proposition. *)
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

(* How [Coq_transl.add_def_eq_axiom] states the definition of a symbol: by the
   lifting of a function, of a fixpoint or of a case under the name of the
   symbol, by nothing for a symbol defined as itself, by the unfolding axiom
   of a type, by an equivalence, with an equation of terms or without, or by
   an equation. *)
type definition_statement =
  | Def_lambda
  | Def_fixpoint
  | Def_case
  | Def_none
  | Def_type_unfolding
  | Def_equivalence of bool
  | Def_equation

(* The [definition_statement] of the symbol [name] defined by [value] at the
   type [ty]: a function, a fixpoint and a case are lifted whatever [ty];
   otherwise the value of a type, at [Set] or [Type], is unfolded, a
   proposition, at [Prop], is stated by an equivalence, with the equation of
   terms of [has_term_equation], and any other value by an equation.  A let
   or a cast with a free variable is defined by the function of its free
   variables ([lift_definition]), so it is lifted as a function. *)
let definition_statement name value ty =
  match value with
  | Lam _ -> Def_lambda
  | Fix _ -> Def_fixpoint
  | Case _ -> Def_case
  | Const c when c = name -> Def_none
  | _ ->
      match ty with
      | SortSet | SortType -> Def_type_unfolding
      | SortProp -> Def_equivalence (has_term_equation value)
      | _ -> Def_equation

(* The definition of the symbol [name] by [value] at the closed type [ty]:
   its sort is [SortProp] when [ty] is a proposition, and [SortType]
   otherwise. *)
let closed_definition name value ty =
  mk_def name value ty
    (if Coq_typing.check_prop [] ty then SortProp else SortType)

(* The definition of the symbol [name] that stands for the value [value] at
   the type [ty] in [ctx], with the term that stands for the value: the
   function of the free variables of [value] and [ty], at the product of
   their types, a [closed_definition], and [name] applied to the variables.
   It is the definition of the symbol of a let ([Coq_transl.remove_let],
   which puts the term in place of the variable of the let) and of a cast
   ([Coq_transl.remove_cast], which puts it in place of the cast). *)
let lift_definition ctx name value ty =
  let fvars = get_fvars ctx (App (value, ty)) in
  (closed_definition name (mk_long_lam fvars value) (mk_long_prod fvars ty),
   mk_long_app (Const name) (mk_vars fvars))

(* Bounds on guard expansion

   A guard at an enumeration, a subset or an empty type is expanded at every
   occurrence ([Coq_transl.guard_leaf]): at an enumeration to the disjunction
   of its constructor tags, each with its proof payloads, at a subset to the
   guard of its carrier with its payloads.  A payload is a formula whose
   quantifiers are guarded in turn, so an expansion can hold the expansion of
   another guard, and nothing bounds the result: the guard at [loopE], whose
   constructor [rollE : (exists _ : loopE, True) -> loopE] has a payload over
   [loopE] itself, expands into itself, and a chain of declarations with two
   payloads over the previous one doubles at each link.  Before the class of
   an instance is memoized, [bounded_class] walks the expansion of its guard
   symbolically, building no formula, and gives the instance the regular
   class -- the typing atom at every guard, its constructors in terms, its
   matches and its structural axioms -- when the expansion is cyclic or
   holds more than [opt_guard_expansion_budget] symbols.

   A node of the walk is an instance whose guard is expanded, in the canonical
   form of [expansion_key], and its edges are the guards at such instances
   that its expansion holds.  The walk is a depth-first search which closes
   the strongly connected components on its way (Tarjan's algorithm).  The
   members of a component of more than one node, and a node with an edge to
   itself, are on a cycle; the walk explores the whole component before it
   closes it, so whichever member it starts from, every member is found on
   the cycle.  A node on no cycle counts the symbols of its own expansion and
   of the expansions its edges lead to, an edge to a node on a cycle counting
   as the typing atom, and an instance over the budget makes every instance
   whose expansion holds it over the budget too.

   An expansion holds another guard wherever the translation of what it
   converts makes one, and every such path is an edge of the walk.  The walk
   follows the conversion of terms as [Coq_transl.convert_term], [convert]
   and [convert_unbridged] perform it, deciding by the predicates they decide
   by -- [proof_like_after_erasure], [lifts_proposition],
   [is_membership_candidate], [has_membership_bridge],
   [case_proof_dependencies], [lift_definition] and [definition_statement]
   -- into the lifts that put a subterm in an axiom of its own, and the
   axioms of a lift as [Coq_transl.lambda_lifting], [fix_lifting] and
   [case_lifting] state them.  It walks a term in one of two modes:
   counting, in which what it meets counts toward the node, and shared, in
   which it follows the edges alone.

   What the walk counts.  The expansion of a node is walked counting, and so
   is, in the mode of what meets it, a lift that the translation mints at
   each conversion, since an expansion that meets it holds its axioms:
   [$_prop_] for a proposition in term position; [$_let_] and [$_cast_],
   with the axioms of their definitions, which [definition_statement] gives
   -- the lifting of a function, of a fixpoint or of a case under its name,
   the unfolding of a type, which holds the guard at the value, an
   equivalence or an equation; the lift of a case on a proof or with a free
   proof variable; and a lift whose key in the translation holds a minted
   symbol.
   A let is walked as the translation converts it: its variable is replaced
   in its body by a symbol of the walk applied to the free variables of the
   let ([lift_definition]), whose definition [Defhash] holds while the body
   is walked, so that the classification, the typing and the head reduction
   of [saturated_occurrence] see through it as through the symbol of
   [$_let_].  A fixpoint is lifted likewise, its components being symbols of
   the walk ([walk_symbol]).  A lift of a term that mentions such a symbol,
   in itself or in the type of a variable of its context, is keyed in the
   translation by a symbol minted at each conversion of the let or each
   lifting of the fixpoint, and is walked once per symbol.  Within a lift,
   what the translation compiles under the name of the lift is walked in
   the mode of the lift, by the conditions of the function [compile_case]
   local to [Coq_transl.case_lifting]: its leading lambdas, a fixpoint or a
   case after them, the bounds of a case into a proposition on a variable,
   the branches of a case on a proof that is a variable, of a case on a
   subset with no index, collapsed to its carrier, and of a case on a
   variable of the lift.  The branches of that last case are its
   constructor patterns put for the variable, the parameters of the
   instance converted in each pattern, at each equation, and the arguments
   of the branch that are no proof made variables of the lift, those that
   the indices of the occurrence ford ([ford_indices]) put for their
   values; the bounds state the index equations of each branch.  The
   indices of an occurrence on no cycle are converted within its expansion,
   wherever the occurrence is, so they are walked counting in either
   mode.

   What the walk follows for its edges alone.  A lift that the translation
   shares through its cache, keyed by the canonical form of the lifted term
   in its context -- [$_lam_], [$_fix_], a case that closes over no proof on
   a scrutinee that is no proof, the lift [$_type_] or [$_arrow_] of a
   product with its unfolding axiom, and the membership bridge of a type
   that occurs as a term -- is emitted once per problem.  An expansion that
   meets it holds its occurrence, which counts in the mode of what meets it:
   the symbol of the lift applied to the free variables of the lifted term,
   a case on a term that is not a variable included, the right-hand side of
   whose link axiom, the lift of the case on a variable applied to the
   converted term, [case_link] walks with the axioms; for the lift of a
   product, the size of the product, whose occurrence [$_arrow(A', B')]
   holds the converted domain and codomain; and nothing for a bridge, which
   has no occurrence.  Its axioms are walked shared, once per node, even
   beneath a minted lift.  Nothing in them counts toward the node but the
   indices of the occurrences they hold, which are converted within the
   expansion of each occurrence, and the edges are followed, since the
   translation builds the lift within the expansion that first meets it,
   and its edges close cycles: [L] of
   [Inductive L := l0 | l1 : inhabited L -> L] is on a cycle
   through its bridge, which the payload asks for and which holds the
   expansion of the guard at [L].  The axioms are bounded apart: a guard
   that a shared axiom states is the guard at an instance with a verdict of
   its own.  With Hammer ClosureGuards set, the guards that close a lift
   over its free variables are walked with it.

   The count exceeds what is emitted where the walk does not read what the
   translation decides by, or where the excess is harmless:
   - the link equation that the translation may state between a lifted
     function or type and an earlier lift of which it is an instance
     ([Coq_transl.add_link_axiom]) depends on the lifts registered before,
     so the walk counts one for every such lift, over every subterm of it;
   - a membership bridge whose building mints a lift is dropped
     ([Coq_transl.add_membership_bridge]), and the walk, walking it
     counting, as beneath a let whose symbol it mentions, counts it as
     built;
   - a case with a free proof variable is shared within the declaration
     being translated, which the walk does not know, so it is counted at
     each meeting;
   - the walk reads an application spine whole, where the translation erases
     a transport, the type argument of [False_rect] or the proof fields of a
     subset constructor;
   - the walk counts every branch of a case it compiles inline, where the
     translation prunes those whose patterns clash with the lift;
   - the walk counts a case that the translation omits whole: the branches
     of a case on a variable of the lift on an indexed subset whose indices
     ford no argument, as the occurrence does not expose them or their
     telescope cannot be classified (the unforded collapse of the carrier),
     and the link of a case whose scrutinee has a type that cannot be closed
     over the variables of the lift ([Coq_transl.case_aux_value]);
   - the bounds of a case into a proposition state the inhabitation guard,
     the left-hand side and, per branch, the condition and the body in both
     bounds from one conversion, so a lift minted in them is emitted once
     and counted twice;
   - the walk collapses a case on a subset by the class of the instance
     before the bounds ([collapsed_subset]), the translation by the class it
     memoizes, so a subset made regular, whose case the translation states
     through its branch or a link, counts as collapsed;
   - the bounds of a case into a proposition close over the variables of
     the lift with no guard, which the walk counts with ClosureGuards.

   The walk counts less than is emitted in one shape, which no library is
   known to hold.  A function that is an instance of a schema of the
   declaration is stated as the schema applied to the converted terms of
   the instantiation ([Coq_transl.remove_lambda]), which the translation
   caches only when converting them records no dependency of a lift, as a
   case may: otherwise each meeting converts them again, and the walk, which
   reads the function as a shared lift, does not count them.  A chain of
   such functions whose instantiating terms hold two guards at the previous
   link doubles at each link with no verdict.

   One re-entry of a guard remains, which [Coq_transl.expanding_guards] cuts
   to the typing atom: the expansion substitutes the guarded term for a
   variable of the telescope it instantiates, and a lift in a payload that
   guards that term meets the guard being expanded again.  The propositional
   match of [{b : bool | if b then A else B}] is lifted with an inhabitation
   guard at its scrutinee, the guarded term, while the walk reads the
   carrier at its own type, [bool].  The atom states the membership that the
   expansion states, and holds no expansion.  With
   [opt_guard_expansion_bounds] unset the instance keeps its class; after a
   failed walk ([expansion_verdict]) the instance takes the verdict of its
   declaration and otherwise keeps its class, its expansion then being cut
   only where [expanding_guards] cuts: on a cycle on which a guard meets the
   guard at the same type as written, and not where a type reaches itself
   through the variable of a let whose value is a type, in its own payload.

   The count of an instance is an estimate of the symbols of the guard the
   translation emits once the instances on cycles are regular.  It reads the
   carrier, the payloads and the index patterns simplified, as the expansion
   does once it has instantiated them, but the walk instantiates no
   telescope.  Nor is the count exact in the identifiers and connectives of
   the emitted guard: [Byte.byte] counts 1024 against 1535 emitted, the
   sixth link of a chain of enumerations with two payloads over the previous
   one 1268 against 1649, and the sixth link of a chain whose payload is a
   proposition in term position with two guards at the previous one 1709
   against 2216, the axioms of its lifts included.

   The walk reads the declarations and never the memo, so its verdict is a
   function of the instance, of [Defhash] and of the switches the walk and
   the classification read -- Hammer MembershipBridge
   ([is_membership_candidate]), ClosureGuards, IndexTerms
   ([read_constructor]) and, through the [siblings] of the caller,
   MutualFixpoints: it does not depend on the instances classified before,
   on the order in which the translation meets them or on the stack.  The
   verdicts are cleared with the memo at every [Coq_transl.reinit], and the
   switches stay the same between two of them: a switch changes only between
   two commands, and each translation starts with a [reinit].  Every symbol
   that a node counts is also charged to one allowance of the budget for the
   whole walk, which bounds the walk itself.  Every visit charges at least
   one symbol -- a subset its proof fields, an enumeration a tag per
   constructor, any other class its atom -- and a parameter wherever the
   expansion uses it, so an expansion that meets instance after instance at
   distinct parameters, on no cycle, exhausts the allowance.  An instance is
   thus also regular when the nodes its walk visits hold more symbols than
   the budget, whatever its own count -- one whose expansion holds, at the
   typing atom, an instance on a large cycle.

   An instance is regular too when its declaration is, at its formal
   parameters ([expansion_verdict]): the structural axioms of a declaration
   relate its constructor at distinct indices, and they are stated unless
   the declaration is a subset.  The two counts may differ in either
   direction -- a parameter instantiated by a lambda that discards its
   argument simplifies a pattern away, one instantiated by a large payload
   adds to it -- and an instance heavier than its declaration is regular
   beside a declaration that may be a subset, whose structural axioms are
   then not stated: their consequences are lost, nothing is contradicted. *)

exception Expansion_exhausted

type expansion_node = {
  node_index : int;
  (** The order of the first visit. *)
  mutable node_low : int;
  (** The least [node_index] on the stack that the node reaches. *)
  mutable node_on_stack : bool;
  mutable node_cyclic : bool;
  mutable node_symbols : int;
  (** The symbols of the expansion, set when the component of a node on no
      cycle closes. *)
}

(* How the walk counts what it meets: toward the node at each meeting, in its
   expansion and in what the translation emits within it at each conversion;
   or for its edges alone, in a lift that the translation emits once per
   problem. *)
type walk_mode = Counting | Shared

(* The node of the instance [indname params] in [ctx]: the instance and its
   context slice in canonical form, so that the same instance under other
   binder names is the same node. *)
let expansion_key ctx indname params =
  let key =
    Hashing.canonical_key (context_slice ctx params)
      (mk_long_app (Const indname) params)
  in
  (Hashing.key_context key, Hashing.key_term key)

(* The symbols of a lifted symbol applied to the variables [fvars]. *)
let lift_symbols fvars = 1 + 2 * List.length fvars

(* The number of times the expansion of the guard at an instance of class
   [cls] converts each index of its occurrence, by position: once per
   residual equation at the position, once per free occurrence of its
   formal in the carrier, the payloads and the patterns, and at an
   enumeration once per constructor argument that it solves, which the tag
   holds. *)
let index_uses cls =
  let uses formals parts =
    List.mapi
      (fun pos (formal, _) ->
         List.fold_left
           (fun n (solved, eqs, tms) ->
              let at positions =
                List.length (List.filter (( = ) pos) positions)
              in
              List.fold_left
                (fun n tm -> n + free_occurrences formal tm)
                (n + at (List.map snd solved) + at (List.map fst eqs)) tms)
           0 parts)
      formals
  in
  match cls with
  | CSubset
      { carrier_idx; subset_args; prop_args; index_eqs; index_formals; _ } ->
      uses index_formals
        [([], index_eqs,
          snd (List.nth subset_args carrier_idx) ::
            List.map snd prop_args @ List.map snd index_eqs)]
  | CEnum { enum_constructors; enum_index_formals } ->
      uses enum_index_formals
        (List.map
           (fun ctor ->
              (ctor.enum_solved, ctor.enum_index_eqs,
               List.map snd ctor.enum_payloads @
                 List.map snd ctor.enum_index_eqs))
           enum_constructors)
  | CEmpty | CPropSingleton | CRegular -> []

(* The context and the type of the scrutinee of a case whose return type is
   [return_type] in [ctx]: the last binder of the return type, under the
   binders of the indices. *)
let rec scrutinee_type ctx = function
  | Lam (name, ty, (Lam _ as body)) -> scrutinee_type ((name, ty) :: ctx) body
  | Lam (_, ty, _) -> Some (ctx, ty)
  | _ -> None

(* The parameters of the family of the scrutinee of a case with
   [params_num] parameters, the return type [return_type] and the raw return
   type [raw_return_type], as [Coq_transl.case_lifting] reads them: the
   arguments of the scrutinee type of the return type, or of the raw return
   type when the first holds too few. *)
let case_parameters return_type raw_return_type params_num =
  let read return_type =
    match scrutinee_type [] return_type with
    | Some (_, ty) ->
        let (_, args) = flatten_app ty in
        if List.length args >= params_num then
          Some (Hhlib.take params_num args)
        else None
    | None -> None
  in
  match read return_type with
  | Some params -> params
  | None -> Option.default [] (read raw_return_type)

(* A branch of a case on a variable, as [Coq_transl.prepare_case_branch]
   prepares it. *)
type case_branch = {
  branch_ctx : (string * coqterm) list;
  (** The context of the body, with the arguments that are no proof. *)
  branch_vars : (string * coqterm) list;
  (** The arguments that are no proof and that no index fords. *)
  branch_premises : coqterm list;
  (** The types of the arguments that are proofs. *)
  branch_pattern : coqterm;
  (** The constructor applied to the parameters and to its arguments. *)
  branch_condition : coqterm list;
  (** The index equations of the bounds of a case into a proposition. *)
  branch_body : coqterm;
}

(* The branches of a case in [ctx] on a variable of the type [scrutinee], or
   on a proof when [scrutinee] is [None], with the branches [branches] of the
   constructors [constrs] of [indname] at the parameters [params], as
   [Coq_transl.case_lifting] prepares those of the constructors that
   [Defhash] holds, their arguments being the binders of the branches.  A
   proof argument is the erased proof.  On a variable, the indices of its
   type ford arguments ([ford_indices]), each argument forded being the
   index, and the positions that no argument fords are the index equations;
   nothing is forded on a proof, on a family with no index, or when the
   positions of the indices cannot be classified. *)
let case_branches ~siblings ctx indname params params_num scrutinee constrs
    branches =
  let indexing =
    match scrutinee, get_inductive indname with
    | Some ty, Some (_, _, ind_ty, _) ->
        begin match occurrence_indices indname ty with
        | Some (_ :: _ as indices) ->
            begin try
              Some (indices,
                    informative_index_mask ctx
                      (index_formals_of (Coq_typing.get_type_args ind_ty)
                         params params_num))
            with e when CErrors.noncritical e -> None
            end
        | Some [] | None -> None
        end
    | _ -> None
  in
  let rec conditions indices patterns mask =
    match indices, patterns, mask with
    | index :: indices, pattern :: patterns, keep :: mask ->
        let rest = conditions indices patterns mask in
        if keep && index <> pattern then mk_eq index pattern :: rest else rest
    | _ -> []
  in
  let prepare cname (arity, tm) =
    let rec peel ctx vars premises spine arity tm =
      match tm with
      | Lam (name, ty, body) when arity > 0 ->
          if check_prop ctx ty then
            let proof = mk_proof_cast ty in
            peel ctx vars (ty :: premises) (proof :: spine) (arity - 1)
              (simple_subst name proof body)
          else
            peel ((name, ty) :: ctx) ((name, ty) :: vars) premises
              (Var name :: spine) (arity - 1) body
      | _ -> (ctx, List.rev vars, premises, List.rev spine, tm)
    in
    let (ctx, vars, premises, spine, body) = peel ctx [] [] [] arity tm in
    let (solved, condition) =
      match indexing with
      | Some (indices, mask) ->
          let (patterns, formals) =
            constructor_index_data ~siblings params params_num cname
          in
          let rename tm =
            List.fold_left2
              (fun tm (formal, _) arg -> simple_subst formal arg tm)
              tm formals spine
          in
          let fording =
            ford_indices mask indices vars (List.map rename patterns)
          in
          (List.map (fun s -> (s.ford_arg, s.ford_value)) fording.ford_solved,
           conditions indices fording.ford_patterns mask)
      | None -> ([], [])
    in
    let solve tm =
      List.fold_left
        (fun tm (name, value) -> simple_subst name value tm) tm solved
    in
    { branch_ctx = ctx;
      branch_vars =
        List.filter_map
          (fun (name, ty) ->
             if List.mem_assoc name solved then None else Some (name, solve ty))
          vars;
      branch_premises = List.map solve premises;
      branch_pattern = solve (mk_long_app (Const cname) (params @ spine));
      branch_condition = condition;
      branch_body = solve body }
  in
  List.concat
    (List.map2
       (fun cname branch ->
          if Defhash.mem cname then [prepare cname branch] else [])
       constrs branches)

(* The body of the branch [branches] of a case in [ctx] on [matched], of the
   family [indname] at the parameters [params], on a subset with no index:
   the scrutinee in place of the carrier and the erased proofs in place of
   the proof fields, as the local [collapse_subset_case] of
   [Coq_transl.case_lifting] builds it, or [None] for a case on any other
   instance.  The class is that of the instance before the bounds, and an
   instance that cannot be classified is regular, as in
   [guard_occurrence]. *)
let collapsed_subset ~siblings ctx indname params matched branches =
  match branches with
  | [(arity, branch)] ->
      begin match
        (try unbounded_occurrence_class ~siblings ctx indname params
         with e when CErrors.noncritical e -> CRegular)
      with
      | CSubset { carrier_idx; index_formals = []; _ } ->
          let rec collapse idx tm =
            match tm with
            | Lam (name, ty, body) when idx < arity ->
                collapse (idx + 1)
                  (if idx = carrier_idx then simple_subst name matched body
                   else subst_proof name ty body)
            | _ -> tm
          in
          Some (collapse 0 branch)
      | _ -> None
      end
  | _ -> None

(* The number of symbols minted by [walk_symbol], which is never reset. *)
let walk_symbol_count = ref 0

(* A symbol of [walk_expansion] for a let, a cast or a component of a
   fixpoint, [prefix] being the prefix of the symbol the translation mints
   for it ([Coq_transl.remove_let], [Coq_transl.remove_cast],
   [Coq_transl.fix_lifting]): [prefix] followed by [$] and a number of a
   supply of its own.  The walk consumes no fresh identifier of the
   translation, and no symbol the translation mints under these prefixes
   ends with [$] and a number: each ends with a number after [_], or with the
   name of a binder, which holds no [$] but in [$Anonymous].  The walk
   removes the definition of its symbol from [Defhash] when it leaves the
   body of the let or the fixpoint, but a cache that outlives the walk and is
   keyed by the names of constants may still hold the symbol -- that of
   [Coq_typing.is_constructor], and the [siblings] of the caller, which the
   classification consults; the walk writes neither the memo of [classify],
   nor [expansion_verdicts] at a node it reaches, nor any cache of [Hashing].
   Since the supply is never reset, a symbol is unique in the process, and no
   such cache can take one symbol for another. *)
let walk_symbol prefix =
  incr walk_symbol_count;
  prefix ^ "$" ^ string_of_int !walk_symbol_count

(* The walk from the instance [indname params] in [ctx] of class [cls].  The
   functions [guard], [quantifier] and [formula] follow [Coq_transl.make_guard]
   and [Coq_transl.prop_to_formula], a binder whose type is a proposition
   being a premise, with the erased proof substituted for its variable, and
   any other binder a guarded quantifier; [term], [value] and [unbridged]
   follow [Coq_transl.convert_term], [Coq_transl.convert] and
   [Coq_transl.convert_unbridged]; [product] follows [Coq_transl.remove_type]
   and [unfolding] [Coq_transl.type_to_guard]; [lambda_lifting], [fixpoint]
   and [case] follow [Coq_transl.lambda_lifting], [Coq_transl.fix_lifting]
   and [Coq_transl.case_lifting] under the name of a lift; [definition_lift]
   follows [Coq_transl.add_def_eq_axiom]; and the expansion of a node follows
   [Coq_transl.expand_guard_leaf], which simplifies the carrier, the payloads
   and the index patterns.  A term with no lifted subterm counts as many
   symbols as it has nodes.  The subject of a guard, an index and an erased
   proof count one symbol each: they are variables of the walk, which
   instantiates no telescope. *)
let walk_expansion ~siblings ctx indname params cls =
  let budget = opt_guard_expansion_budget in
  let saturate n = min n (budget + 1) in
  let nodes = Hashtbl.create 17 in
  let stack = ref [] in
  let visited = ref 0 in
  let charged = ref 0 in
  (* The symbols of [walk_symbol] that stand for the variables of the lets
     and of the fixpoints around the term walked, and the keys of the lifts
     of terms that mention one of them, which the walk has met. *)
  let minted = ref [] in
  let minted_lifts = Hashtbl.create 17 in
  (* [continue ()] with the definitions [defs] of symbols of the walk in
     [Defhash] and among [minted], from which they are removed when it
     returns or raises. *)
  let with_definitions defs continue =
    let outer = !minted in
    List.iter Defhash.add defs;
    minted := List.map coqdef_name defs @ outer;
    Fun.protect
      ~finally:(fun () ->
        List.iter (fun def -> Defhash.remove (coqdef_name def)) defs;
        minted := outer)
      continue
  in
  let expanded ctx ty =
    guard_occurrence (unbounded_occurrence_class ~siblings) ctx ty
  in
  (* The key of the lift of kind [kind] of [tm] in [ctx], the canonical form
     of [tm] in its context slice, as the translation keys it, and whether
     [tm] or a type of that slice mentions a symbol among [minted], so that
     the key of the translation holds a symbol minted at each conversion. *)
  let lift_key kind ctx tm =
    let slice = context_slice ctx [tm] in
    let key = Hashing.canonical_key slice tm in
    ((kind, Hashing.key_context key, Hashing.key_term key),
     List.exists (term_mentions_const !minted) (tm :: List.map snd slice))
  in
  let rec visit key ctx params cls =
    let node = {
      node_index = !visited; node_low = !visited; node_on_stack = true;
      node_cyclic = false; node_symbols = 0;
    } in
    incr visited;
    Hashtbl.add nodes key node;
    stack := node :: !stack;
    let own = ref 0 in
    let edges = ref [] in
    let met = Hashtbl.create 17 in
    let emit mode n =
      if mode = Counting then begin
        own := saturate (!own + n);
        charged := !charged + n;
        if !charged > budget then raise Expansion_exhausted
      end
    in
    let rec edge mode ctx ty (indname, params, indices, cls) =
      let key = expansion_key ctx indname params in
      let target =
        match Hashtbl.find_opt nodes key with
        | Some target ->
            if target.node_on_stack then begin
              node.node_low <- min node.node_low target.node_index;
              if target == node then node.node_cyclic <- true
            end;
            target
        | None ->
            let target = visit key ctx params cls in
            node.node_low <- min node.node_low target.node_low;
            target
      in
      (* A target still on the stack is in the component of this node.  The
         indices of an occurrence on no cycle are converted within the
         expansion, which the occurrence emits wherever it is, so they count
         toward this node in any mode. *)
      if target.node_on_stack || target.node_cyclic then begin
        emit mode 2;
        unbridged mode ctx ty
      end else begin
        List.iteri
          (fun pos uses ->
             match List.nth_opt indices pos with
             | Some index -> for _ = 1 to uses do term Counting ctx index done
             | None -> ())
          (index_uses cls);
        if mode = Counting then edges := target :: !edges
      end
    (* A lift of [tm] that the translation finds in its cache under the
       canonical form of [tm] in its context, met in [mode] and walked by
       [walk].  When [tm] or the type of a variable of its context mentions a
       symbol of the walk, the key of the translation holds a symbol minted
       at each conversion of the let or each lifting of the fixpoint: the
       lift is built at that conversion and shared within it alone, and it is
       walked in [mode] once per symbol.  Any other such lift is emitted once
       per problem, wherever it is met, and walked once per node for its
       edges. *)
    and shared mode kind ctx tm walk =
      let (key, minted_key) = lift_key kind ctx tm in
      let (walked, mode) =
        if minted_key then (minted_lifts, mode) else (met, Shared)
      in
      if not (Hashtbl.mem walked key) then begin
        Hashtbl.add walked key ();
        walk mode
      end
    and closure mode ctx vars =
      if !opt_closure_guards then
        List.iter (fun (_, ty) -> guard mode ctx ty) vars
    (* The symbol of the lift of [tm] at its occurrence, applied to the free
       variables of [tm], which it returns. *)
    and occurrence mode ctx tm =
      let fvars = get_fvars ctx tm in
      emit mode (lift_symbols fvars);
      fvars
    and shared_lift mode kind ctx tm walk =
      let fvars = occurrence mode ctx tm in
      shared mode kind ctx tm (fun mode -> walk mode fvars)
    (* An axiom of a lift closed over [vars] in [ctx] whose left-hand side is
       the symbol of the lift applied to [args]: its connective, its
       quantifiers, its left-hand side, in which a variable of the lift,
       never a proof, counts one symbol, and, with Hammer ClosureGuards, the
       guards at the variables. *)
    and equation mode ctx vars args =
      emit mode (2 + List.length vars + List.length args);
      List.iter
        (function Var _ -> emit mode 1 | arg -> term mode ctx arg) args;
      closure mode ctx vars
    (* The link equation that the translation may state between a lifted
       function or type [tm] and an earlier lift of which it is an instance
       ([Coq_transl.add_link_axiom]), which converts as terms the subterms of
       [tm] that instantiate the earlier lift.  Whether there is one depends
       on the lifts registered before, which the walk does not read, so it
       counts one for every such lift, over every subterm of [tm]. *)
    and link mode ctx tm =
      match tm with
      | Lam (name, ty, body) | Prod (name, ty, body) ->
          term mode ctx ty;
          link mode ((name, ty) :: ctx) body
      | _ -> term mode ctx tm
    and guard mode ctx ty =
      match ty with
      | Prod (name, ty1, ty2) when not opt_type_lifting ->
          quantifier mode ctx name ty1 ty2 (guard mode)
      | Prod _ ->
          emit mode 2;
          product mode ctx ty
      | _ ->
          begin match expanded ctx ty with
          | Some (_, _, _, CEmpty) -> emit mode 1
          | Some occurrence -> edge mode ctx ty occurrence
          | None ->
              emit mode 2;
              unbridged mode ctx ty
          end
    (* A binder of [name] at [ty] over [body], walked on by [continue]: a
       premise when [ty] is a proposition, whose proof [body] holds erased,
       and a guarded variable otherwise. *)
    and quantifier mode ctx name ty body continue =
      emit mode 1;
      if check_prop ctx ty then begin
        formula mode ctx ty;
        continue ctx (subst_proof name ty body)
      end else begin
        let ctx = (name, ty) :: ctx in
        guard mode ctx ty;
        continue ctx body
      end
    and formula mode ctx tm =
      match tm with
      | Prod (name, ty, body) -> quantifier mode ctx name ty body (formula mode)
      | _ -> unbridged mode ctx tm
    and term mode ctx tm =
      if proof_like_after_erasure ctx tm then emit mode 1
      else if lifts_proposition ctx tm then begin
        (* [$_prop_], minted at each conversion, and its equivalence *)
        let fvars = occurrence mode ctx tm in
        equation mode ctx fvars (mk_vars fvars);
        value mode ctx tm
      end else value mode ctx tm
    and value mode ctx tm =
      begin match tm with
      | (App _ | Const _)
        when is_membership_candidate tm &&
             has_membership_bridge expanded ctx tm ->
          shared mode "member" ctx tm (fun mode ->
            emit mode 4;
            closure mode ctx (context_slice ctx [tm]);
            unbridged mode ctx tm;
            guard mode ctx tm)
      | _ -> ()
      end;
      unbridged mode ctx tm
    and unbridged mode ctx tm =
      match tm with
      | Quant (_, (name, ty, body)) ->
          quantifier mode ctx name ty body (formula mode)
      | Equal (x, y) ->
          emit mode 1;
          term mode ctx x;
          term mode ctx y
      | App (App (Const c, x), y) when is_bin_logop c ->
          emit mode 1;
          formula mode ctx x;
          formula mode ctx y
      | App (Const "~", x) ->
          emit mode 1;
          formula mode ctx x
      | App (App (Const "$HasType", x), ty) ->
          value mode ctx x;
          guard mode ctx ty
      | App (x, y) ->
          emit mode 1;
          value mode ctx x;
          term mode ctx y
      | Lam _ ->
          shared_lift mode "lam" ctx tm (fun mode fvars ->
            lambda_lifting mode ctx fvars tm;
            link mode ctx tm)
      | Case _ ->
          let fvars = occurrence mode ctx tm in
          let walk mode = case mode ctx fvars (mk_vars fvars) tm in
          if case_proof_dependencies ctx tm = Some [] then
            shared mode "case" ctx tm walk
          else
            walk mode
      | Cast (Const "$Proof", _) ->
          emit mode 1
      | Cast (body, ty) ->
          let (def, occurrence) =
            lift_definition ctx (walk_symbol "$_cast_") body ty
          in
          if coqdef_sort def = SortProp then
            emit mode 1
          else begin
            value mode ctx occurrence;
            definition_lift mode def
          end
      | Fix (_, _, _, names, types, bodies) ->
          shared_lift mode "fix" ctx tm (fun mode fvars ->
            fixpoint mode ctx fvars names types bodies)
      | Let (defined, (name, ty, body)) ->
          let (def, occurrence) =
            lift_definition ctx (walk_symbol ("$_let_" ^ name ^ "_")) defined ty
          in
          with_definitions [def] (fun () ->
            if coqdef_sort def <> SortProp then definition_lift mode def;
            value mode ctx (simple_subst name occurrence body))
      | Prod _ ->
          if check_prop ctx tm then formula mode ctx tm else product mode ctx tm
      | Var _ | Const _ | SortProp | SortSet | SortType | IndType _ ->
          emit mode 1
    (* The axioms of the definition [def] of the symbol of a let or a cast
       met in [mode], which is not a proposition, as its
       [definition_statement] states them ([Coq_transl.add_def_eq_axiom]),
       minted at each conversion of the let or the cast.  A function, a
       fixpoint and a case are lifted under the name of the symbol, with no
       link equation, which the walk of a lifted function as a term would
       count over its binder types. *)
    and definition_lift mode (name, defined, ty, _) =
      match definition_statement name defined ty with
      | Def_lambda | Def_fixpoint | Def_case ->
          lambda_lifting mode [] [] defined
      | Def_none -> ()
      | Def_type_unfolding ->
          emit mode 4;
          unfolding mode [] defined
      | Def_equivalence term_equation ->
          equation mode [] [] [];
          formula mode [] defined;
          if term_equation then begin
            equation mode [] [] [];
            value mode [] defined
          end
      | Def_equation ->
          equation mode [] [] [];
          value mode [] defined
    (* The right-hand side of the equation of a lift: a proposition is a
       formula, any other term a term. *)
    and definition mode ctx tm =
      if check_prop ctx tm then formula mode ctx tm else term mode ctx tm
    (* The lifting of [tm] in [ctx] closed over [vars]: its leading lambdas
       are variables of its axioms, a fixpoint or a case after them is lifted
       in turn under the same name, and any other body is the right-hand side
       of its equation, an atomic proposition with its equation of terms as
       well. *)
    and lambda_lifting mode ctx vars tm =
      match tm with
      | Lam (name, ty, body) ->
          lambda_lifting mode ((name, ty) :: ctx) (vars @ [(name, ty)]) body
      | Fix (_, _, _, names, types, bodies) ->
          fixpoint mode ctx vars names types bodies
      | Case _ -> case mode ctx vars (mk_vars vars) tm
      | _ ->
          let args = mk_vars vars in
          equation mode ctx vars args;
          definition mode ctx tm;
          if check_prop ctx tm && has_term_equation tm then begin
            equation mode ctx vars args;
            term mode ctx tm
          end
    (* The lifting in [ctx], closed over [vars], of the fixpoint of the
       components [names] at the types [types] with the bodies [bodies]: each
       component is a symbol minted at each lifting, defined in [Defhash] at
       its type closed over [vars], and applied to [vars] in the bodies, each
       of which is a [lambda_lifting]. *)
    and fixpoint mode ctx vars names types bodies =
      let symbols =
        List.map (fun name -> walk_symbol ("$_fix_" ^ name ^ "_")) names
      in
      let defs =
        List.map2
          (fun symbol ty ->
             closed_definition symbol (Const symbol) (mk_long_prod vars ty))
          symbols types
      in
      let components =
        List.map2
          (fun name symbol -> (name, mk_long_app (Const symbol) (mk_vars vars)))
          names symbols
      in
      with_definitions defs (fun () ->
        List.iter
          (fun body ->
             lambda_lifting mode ctx vars
               (List.fold_left
                  (fun body (name, component) ->
                     simple_subst name component body)
                  body components))
          bodies)
    (* The lifting of the case [tm] in [ctx] closed over [vars], its
       left-hand side the symbol of the lift applied to [args], as the
       function [compile_case] local to [Coq_transl.case_lifting] compiles
       it, by the conditions it decides by, its branches as
       [case_branches] prepares them.  A case into a proposition and a case
       on a proof have no axiom when [Defhash] lacks a constructor of their
       family.  A case into a proposition is, on a variable, its two
       bounds, each with the inhabitation guard at the scrutinee and, per
       branch, the guards at the arguments of the branch, the premises of
       its proof arguments, its condition -- the equation of the scrutinee
       with the constructor pattern and the index equations -- and its body,
       a formula.  A case on a proof that is a variable, a case on a
       variable of [vars] and a case on a subset with no index, collapsed to
       its carrier, are compiled inline, the body of a branch in turn.  On a
       variable of [vars], the arguments of a branch that are no proof are
       variables of the lift in place of the variable, and the constructor
       pattern is put for the variable in the left-hand side, in the types
       of the variables after it and in the body.  Any other case is the
       [case_link] of its scrutinee.  A function is compiled inline, a proof
       binder being erased, and any other body is the right-hand side of an
       equation. *)
    and case mode ctx vars args tm =
      match simpl tm with
      | Case (indname, matched, return_type, raw_return_type, params_num,
              branches) ->
          let (constrs, ind_ty) =
            match get_inductive indname with
            | Some (constrs, _, ind_ty, _) -> (constrs, ind_ty)
            | None -> failwith "case"
          in
          let params =
            case_parameters return_type raw_return_type params_num
          in
          let prepared scrutinee =
            case_branches ~siblings ctx indname params params_num scrutinee
              constrs branches
          in
          let link () =
            case_link mode ctx vars args
              (indname, matched, return_type, raw_return_type, params_num,
               branches)
          in
          let complete = List.for_all Defhash.mem constrs in
          if returns_proposition ctx return_type then begin
            if complete then
              match matched with
              | Var name ->
                  let ty = List.assoc name vars in
                  for _ = 1 to 2 do
                    equation mode ctx vars args;
                    if check_prop ctx ty then formula mode ctx ty
                    else guard mode ctx ty
                  done;
                  emit mode 1;
                  List.iter
                    (fun branch ->
                       let ctx = branch.branch_ctx in
                       let condition =
                         join_right mk_and
                           (mk_eq matched branch.branch_pattern ::
                              branch.branch_condition)
                       in
                       for _ = 1 to 2 do
                         emit mode
                           (1 + List.length branch.branch_vars +
                              List.length branch.branch_premises);
                         List.iter (fun (_, ty) -> guard mode ctx ty)
                           branch.branch_vars;
                         List.iter (formula mode ctx) branch.branch_premises;
                         formula mode ctx condition;
                         definition mode ctx branch.branch_body
                       done)
                    (prepared (Some ty))
              | _ -> link ()
          end else if Coq_typing.check_type_target_is_prop ind_ty then begin
            if complete then
              match matched with
              | Var _ ->
                  List.iter
                    (fun branch ->
                       case mode branch.branch_ctx vars args branch.branch_body)
                    (prepared None)
              | _ -> link ()
          end else begin
            match
              collapsed_subset ~siblings ctx indname params matched branches,
              matched
            with
            | Some body, _ -> case mode ctx vars args body
            | None, Var name when List.mem_assoc name vars ->
                let rec split = function
                  | (var, _) :: after when var = name -> ([], after)
                  | var :: rest ->
                      let (before, after) = split rest in
                      (var :: before, after)
                  | [] -> ([], [])
                in
                let (before, after) = split vars in
                List.iter
                  (fun branch ->
                     let subst = simple_subst name branch.branch_pattern in
                     case mode branch.branch_ctx
                       (before @ branch.branch_vars @
                          List.map (fun (var, ty) -> (var, subst ty)) after)
                       (List.map subst args) (subst branch.branch_body))
                  (prepared (Some (List.assoc name vars)))
            | None, _ -> link ()
          end
      | Lam (name, ty, body) ->
          if check_prop ctx ty then
            case mode ctx vars args (subst_proof name ty body)
          else
            case mode ((name, ty) :: ctx) (vars @ [(name, ty)])
              (args @ [Var name]) body
      | body ->
          equation mode ctx vars args;
          definition mode ctx body
    (* The equation of the symbol of the case on [matched] in [ctx] closed
       over [vars], its left-hand side the symbol applied to [args], with the
       lift of the case on a variable, a function of the scrutinee, applied
       to the converted scrutinee unless the scrutinee is a proof, which the
       equation leaves out.  That lift is minted at each conversion when its
       scrutinee is a proof or when it closes over a proof, and shared
       otherwise. *)
    and case_link mode ctx vars args
        (indname, matched, return_type, raw_return_type, params_num,
         branches) =
      equation mode ctx vars args;
      let on_variable =
        Case (indname, Var "$case", return_type, raw_return_type, params_num,
              branches)
      in
      let aux = Lam ("$case", SortType, on_variable) in
      let fvars = occurrence mode ctx aux in
      let (scrutinee_ctx, scrutinee_ty) =
        match scrutinee_type ctx return_type with
        | Some scrutinee -> scrutinee
        | None -> (ctx, SortType)
      in
      let walk mode =
        let vars = fvars @ [("$case", scrutinee_ty)] in
        case mode (("$case", scrutinee_ty) :: scrutinee_ctx) vars
          (mk_vars vars) on_variable
      in
      if check_prop scrutinee_ctx scrutinee_ty then
        walk mode
      else begin
        emit mode 1;
        term mode ctx matched;
        if case_proof_dependencies ctx aux = Some [] then
          shared mode "case" ctx aux walk
        else
          walk mode
      end
    and product mode ctx ty =
      emit mode (term_size ty);
      shared mode "type" ctx ty (fun mode ->
        closure mode ctx (get_fvars ctx ty);
        begin match ty with
        | Prod (_, ty1, ty2) when is_arrow ctx ty ->
            term mode ctx ty1;
            term mode ctx ty2
        | _ -> link mode ctx ty
        end;
        emit mode 4;
        unfolding mode ctx ty)
    and unfolding mode ctx ty =
      match ty with
      | Prod (name, ty1, ty2) ->
          quantifier mode ctx name ty1 ty2 (unfolding mode)
      | _ -> guard mode ctx ty
    in
    let telescope formals args =
      List.fold_left (fun ctx arg -> arg :: ctx) (List.rev_append formals ctx) args
    in
    let equations ctx eqs =
      List.iter
        (fun (_, pattern) ->
           emit Counting 2;
           term Counting ctx (simpl pattern))
        eqs
    in
    begin match cls with
    | CSubset
        { carrier_idx; subset_args; prop_args; index_eqs; index_formals; _ } ->
        let ctx = telescope index_formals subset_args in
        emit Counting (List.length prop_args + List.length index_eqs);
        guard Counting ctx (simpl (snd (List.nth subset_args carrier_idx)));
        List.iter
          (fun (_, prop_ty) -> formula Counting ctx (simpl prop_ty))
          prop_args;
        equations ctx index_eqs
    | CEnum { enum_constructors; enum_index_formals } ->
        (* [x = c(params, args) & ...] and its disjunction *)
        List.iter
          (fun ctor ->
             emit Counting (4 + List.length ctor.enum_args);
             List.iter (term Counting ctx) params;
             let ctx = telescope enum_index_formals ctor.enum_args in
             List.iter
               (fun (_, payload_ty) ->
                  formula Counting ctx (simpl payload_ty))
               ctor.enum_payloads;
             equations ctx ctor.enum_index_eqs)
          enum_constructors
    | CEmpty | CPropSingleton | CRegular ->
        emit Counting 1
    end;
    if node.node_low = node.node_index then begin
      let rec close members =
        match !stack with
        | member :: rest ->
            stack := rest;
            member.node_on_stack <- false;
            if member == node then member :: members else close (member :: members)
        | [] -> members
      in
      match close [] with
      | [_] when not node.node_cyclic ->
          node.node_symbols <-
            List.fold_left
              (fun n target -> saturate (n + target.node_symbols))
              !own !edges
      | members ->
          List.iter (fun member -> member.node_cyclic <- true) members
    end;
    node
  in
  try
    let root = visit (expansion_key ctx indname params) ctx params cls in
    if root.node_cyclic then
      Expansion_cyclic
    else if root.node_symbols > budget then
      Expansion_over_budget
    else
      Expansion_bounded
  with Expansion_exhausted -> Expansion_over_budget

(* The decision log: when the environment variable [COQHAMMER_STAGE_R_LOG]
   names a file, [log_decision fields] appends to it one line of the
   [fields ()], separated by tabs.  Several translations may append to one
   file at once, so the file is opened in append mode for each line and the
   line is written in one call.  The log changes nothing that is translated:
   a line that cannot be written is dropped, with a warning on the first one
   of the process.  The fields are computed only when the log is written.
   [log_optional_decision fields] writes the line of [fields ()] where it is
   [Some] and none where it is [None], for a line whose very existence takes
   a computation. *)
let decision_log_warned = ref false

(* Appends the line of [fields] to the decision log [path]. *)
let write_decision path fields =
  let line = String.concat "\t" fields ^ "\n" in
  try
    let channel =
      open_out_gen [Open_wronly; Open_append; Open_creat] 0o644 path
    in
    Fun.protect ~finally:(fun () -> close_out_noerr channel)
      (fun () -> output_string channel line; close_out channel)
  with Sys_error msg ->
    if not !decision_log_warned then begin
      decision_log_warned := true;
      Msg.warning
        ("the decision log COQHAMMER_STAGE_R_LOG=" ^ path ^
         " cannot be written (" ^ msg ^ "); its lines are dropped")
    end

let log_optional_decision fields =
  match Sys.getenv_opt "COQHAMMER_STAGE_R_LOG" with
  | Some path when path <> "" ->
      Option.iter (write_decision path) (fields ())
  | _ -> ()

let log_decision fields = log_optional_decision (fun () -> Some (fields ()))

(* The line [class<TAB>declaration<TAB>parameters<TAB>kind] of the decision
   log for every instance the bounds make regular, each time a walk decides
   it -- once until [clear] -- the kind being [cycle] or [budget].  The
   parameters are those of the canonical [key], with the context slice they
   are typed in when it is not empty. *)
let log_expansion_verdict indname (cctx, ctm) verdict =
  match verdict with
  | Expansion_cyclic | Expansion_over_budget ->
      log_decision (fun () ->
        let listed show items = "[" ^ String.concat ", " (List.map show items) ^ "]" in
        let params = listed string_of_coqterm (snd (flatten_app ctm)) in
        let slice =
          match List.rev cctx with
          | [] -> ""
          | bindings ->
              " in " ^
              listed (fun (name, ty) -> name ^ " : " ^ string_of_coqterm ty) bindings
        in
        let kind = if verdict = Expansion_cyclic then "cycle" else "budget" in
        ["class"; indname; params ^ slice; kind])
  | Expansion_bounded -> ()

(* The formal parameters of the declaration [indname] as [classify_decl]
   classifies it, or [None] for a declaration it leaves unclassified: one with
   a constructor field that mentions a parameter.  A formal parameter can later
   be instantiated by a proposition or a proposition-valued family, so the
   proof/content masks of such fields (and therefore subset classification)
   are not declaration invariants.  [get_type_args] refreshes every binder, so
   the same declaration yields different formal names at every call.  Those
   names are part of the memo key, through both the parameters and the context
   slice they are typed in, so keying on them would file one entry no later
   call can ever look up and re-run the classification every time.  They are
   renamed positionally instead: the key then depends on the declaration
   alone.  The names cannot collide -- a refreshed binder is
   [var_<name>_<id>] and a Rocq identifier holds no [$] -- and they stay
   inside the classification, which reads their types and returns no term
   built over them.  A declaration whose formals cannot be read is left
   unclassified too. *)
let declaration_formals indname =
  match get_inductive indname with
  | None -> None
  | Some (constrs, params_num, _, _)
       when List.exists (constructor_fields_depend_on_params params_num) constrs ->
      None
  | Some (_, params_num, ind_ty, _) ->
      let rec canonical i renaming acc = function
        | [] -> List.rev acc
        | (name, ty) :: formals2 ->
            let name2 = "$decl_param_" ^ string_of_int i in
            let ty2 =
              List.fold_left
                (fun ty (n, n2) -> simple_subst n (Var n2) ty) ty renaming
            in
            canonical (i + 1) ((name, name2) :: renaming)
              ((name2, ty2) :: acc) formals2
      in
      try
        Some (canonical 0 [] []
                (Hhlib.take params_num (Coq_typing.get_type_args ind_ty)))
      with Failure _ -> None

(* The verdict of the bounds on the instance [indname params] in [ctx] of
   class [cls], computed once per [expansion_key] and logged then: that of
   its walk, or, when the walk finds the expansion bounded, that of the
   declaration at its [declaration_formals].  The structural axioms of a
   declaration are stated unless [classify_decl] classifies it as a subset,
   and they hold of its constructor at every instance: injectivity and
   inversion recover the solved indices from a constructor application, so
   an instance collapsed to its carrier beside them would equate distinct
   indices.  A declaration that [classify_decl] leaves unclassified keeps its
   structural axioms whatever the bounds, as every parameter-dependent
   declaration does, and the instances of such an indexed subset are regular
   ([occurrence_class]).  A guard the walk cannot classify is the typing
   atom there as in the translation, [guard_occurrence] answering [None]
   for both.  A walk that fails otherwise -- on a term whose type
   [Coq_typing] cannot compute, which [check_prop] reports as
   [Not_classifiable], or with any other error that [CErrors.noncritical]
   accepts -- counts as bounded: after a failed walk the instance takes the
   verdict of its declaration and otherwise keeps its class, its expansion
   then being cut only where [Coq_transl.expanding_guards] cuts. *)
let rec expansion_verdict ~siblings ctx indname params cls =
  let key = expansion_key ctx indname params in
  match Hashtbl.find_opt expansion_verdicts key with
  | Some verdict -> verdict
  | None ->
      let verdict =
        match
          (try walk_expansion ~siblings ctx indname params cls
           with e when CErrors.noncritical e -> Expansion_bounded)
        with
        | Expansion_bounded -> declaration_verdict ~siblings key indname
        | verdict -> verdict
      in
      Hashtbl.add expansion_verdicts key verdict;
      log_expansion_verdict indname key verdict;
      verdict

(* The verdict of the declaration [indname] at its [declaration_formals], or
   [Expansion_bounded] when it has none or when [key], the instance asking,
   is the declaration at its formals. *)
and declaration_verdict ~siblings key indname =
  match (try declaration_formals indname with Failure _ -> None) with
  | Some formals ->
      let ctx = List.rev formals in
      let params = mk_vars formals in
      if expansion_key ctx indname params = key then
        Expansion_bounded
      else
        begin match
          (try unbounded_occurrence_class ~siblings ctx indname params
           with e when CErrors.noncritical e -> CRegular)
        with
        | (CSubset _ | CEnum _) as cls ->
            expansion_verdict ~siblings ctx indname params cls
        | CEmpty | CPropSingleton | CRegular -> Expansion_bounded
        end
  | None -> Expansion_bounded

(* [cls], the class of the instance [indname params] in [ctx] before the
   bounds, or [CRegular] when its [expansion_verdict] is a cycle or the
   budget.  The walk refreshes binders, and a classification consumes no
   fresh identifier beyond its own telescopes, so the verdict is computed
   with the identifiers returned.  Nothing the walk builds escapes it but the
   declarations it converts first, which [Defhash.find] keeps with their
   identifiers: a problem whose verdicts the bounds do not change is the one
   without them byte for byte, unless the walk is the first to convert a
   declaration whose conversion mints identifiers, a primitive literal, and
   then the two differ in the numbering of fresh identifiers only.  A walk
   that fails counts as bounded ([expansion_verdict]), and unless the
   declaration is regular the translation then meets whatever the expansion
   meets, as without the bounds. *)
let bounded_class ~siblings ctx indname params cls =
  match cls with
  | (CSubset _ | CEnum _) when opt_guard_expansion_bounds ->
      let verdict =
        with_unique_ids_returned (fun () ->
          expansion_verdict ~siblings ctx indname params cls)
      in
      if verdict = Expansion_bounded then cls else CRegular
  | _ -> cls

let classify ?(memoized = true) ~siblings ctx indname params =
  try
    match classifiable_instance indname params with
    | None -> CRegular
    | Some ((_, _, _, _, params) as instance) ->
        let key = occurrence_key ctx indname params in
        (* Destructing the constructor telescopes is by far the expensive part
           of the classification, and [classify] runs at every occurrence of
           every premise type.  It is therefore reached only when the memo
           misses or when the recognized shape genuinely carries occurrence
           terms; the remaining shapes are decided from the declaration. *)
        begin match if memoized then Hashtbl.find_opt memo key else None with
        | Some { memo_erasable = false; _ } ->
            (* The validated verdict was [CRegular], whatever the shape:
               [MRegular], or a shape [validate_subset]/[validate_enum], the
               parameter-dependence demotion of [occurrence_class] or the
               bounds of [bounded_class] rejected.  There is nothing to
               rebuild the telescopes for. *)
            CRegular
        | Some { memo_shape = MEmpty; _ } -> CEmpty
        | Some { memo_shape = MPropSingleton; _ } -> CPropSingleton
        | Some { memo_shape = (MSubset _ | MEnum _) as shape; _ } ->
            occurrence_class indname instance
              (constructor_infos ~siblings ctx instance) shape
        | Some { memo_shape = MRegular; _ } -> CRegular
        | None ->
            let (shape, cls) = unbounded_class ~siblings ctx indname instance in
            let cls = bounded_class ~siblings ctx indname params cls in
            if memoized then
              Hashtbl.add memo key
                { memo_shape = shape; memo_erasable = is_erasable_class cls };
            cls
        end
  with Not_classifiable | Failure _ -> CRegular

(* [has_erasable_content] asks for nothing but this bit at every application
   node of every premise type, and discards the rest of the classification.
   Answering it from the memo is what keeps a [bool] or [sumbool] occurrence
   from rebuilding a constructor telescope per occurrence; only the first
   occurrence of a key runs the classification.

   The bit is memoized rather than the [CSubset]/[CEnum] record itself.  Those
   records escape into emitted terms -- guard expansion substitutes through
   [subset_args] and instantiates [enum_args] into constructor tags -- and
   their binders are globally fresh per classification, which nested guards
   over one formula rely on.  (The [constructor_formals_hash] of [Coq_transl]
   caches such a telescope, but only [Coq_typing.check_prop] ever reads it and
   nothing from it reaches an axiom.)  Returning one record twice would put the
   same binder names in two places of one formula, so the record is rebuilt and
   only the verdict is remembered. *)
let is_erasable_instance ~siblings ctx indname params =
  match classifiable_key ctx indname params with
  | None -> false
  | Some key ->
      begin match Hashtbl.find_opt memo key with
      | Some entry -> entry.memo_erasable
      | None -> is_erasable_class (classify ~siblings ctx indname params)
      end

let classify_decl ~siblings indname =
  (* Declaration-level skips are optional, so use the conservative
     occurrence-independent subset only ([declaration_formals]). *)
  match declaration_formals indname with
  | Some formals ->
      (try Some (classify ~siblings (List.rev formals) indname (mk_vars formals))
       with Failure _ -> None)
  | None -> None

(* What [read] finds of the kernel's declaration [name] in [Defhash]; an
   internal error when it finds nothing. *)
let kernel_record what read name =
  match read name with
  | Some record -> record
  | None ->
      raise (Hammer_errors.HammerError
               ("internal translation error: no kernel record of the "
                ^ what ^ " " ^ name))

(* The facts the kernel records of the declaration [name] in [Defhash], when
   [select] reads them; an internal error otherwise. *)
let declared_facts what select =
  kernel_record what
    (fun name -> Option.bind (Defhash.kernel_facts name) select)

(* The inductive is read from the name term of the constructor's source in
   [Defhash], which is never delayed, so that asking it forces neither the
   conversion of the entry nor its kernel facts: [Hh_term.Constructor_facts]
   does not repeat it. *)
let ctor_inductive =
  kernel_record "constructor"
    (fun cname ->
       Option.bind (Defhash.source cname) Hh_term.constructor_inductive)

let dependent_ctor =
  declared_facts "constructor"
    (function Hh_term.Constructor_facts dep -> Some dep
            | Hh_term.Inductive_facts _ | Hh_term.No_facts -> None)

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

(* Whether each of the arguments [args] in [ctx] of a head of the telescope
   [telescope] is informative ([mask_of_types] of [argument_types]). *)
let argument_mask ctx telescope args =
  mask_of_types ctx (argument_types telescope args)

(* Whether an informative argument of type [ty] is informative at every
   instance of the variables [varying]: the conclusion of [ty], after its
   products, lets and casts, head-reduced as [reduce_head] reduces it, is a
   sort, a constant -- an inductive, or a constant that does not unfold
   -- or a variable not in [varying], whose sort no instance changes; or it
   is any other term, a stuck elimination or one that the reduction could
   not finish, that mentions no variable of [varying], which an instance
   leaves as it is.  A variable of [varying], applied or not, may be a
   proposition at an instance, and so may a stuck elimination that
   mentions one. *)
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

let constructor_argument_mask ~siblings ~varying ctx cname args =
  if not (Defhash.mem cname && Coq_typing.is_constructor cname) then
    None
  else
    with_unique_ids_returned (fun () ->
      try
        match split_constructor cname with
        | Some (indname, params_num, ind_ty, _, telescope)
             when List.compare_lengths args telescope = 0 ->
            begin match get_inductive indname with
            | Some (constrs, _, _, ind_sort)
                 when not (is_prop_inductive ind_sort ind_ty) &&
                      List.for_all Defhash.mem constrs ->
                begin match
                  classify ~memoized:false ~siblings ctx indname
                    (Hhlib.take params_num args)
                with
                | CSubset _ | CPropSingleton | CEmpty -> None
                | CEnum _ | CRegular ->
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
            end
        | _ -> None
      with Not_classifiable -> None)

let family_argument_mask ctx family args =
  match get_inductive family with
  | Some (_, _, ind_ty, _) ->
      with_unique_ids_returned (fun () ->
        try
          if List.compare_lengths args (Coq_typing.get_type_args ind_ty) <> 0
          then None
          else
            Option.map (fun formals -> argument_mask ctx formals args)
              (split_arity (List.length args) ind_ty)
        with Not_classifiable -> None)
  | None -> None

let mutual_block =
  declared_facts "inductive"
    (function Hh_term.Inductive_facts { if_block; _ } -> Some if_block
            | Hh_term.Constructor_facts _ | Hh_term.No_facts -> None)

let same_mutual_block indname family =
  List.mem family (mutual_block indname)

let finite_inductive indname =
  match Defhash.kernel_facts indname with
  | Some (Hh_term.Inductive_facts { if_finite; _ }) -> if_finite
  | Some (Hh_term.Constructor_facts _ | Hh_term.No_facts) | None -> false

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
  List.map
    (fun (name, ty) ->
       (name,
        List.fold_left
          (fun ty (formal, value) -> simple_subst formal value ty)
          ty substitutions))
    args

let rec has_erasable_content ~siblings ctx tm =
  let classifies_here =
    match flatten_app tm with
    | Const indname, args -> is_erasable_instance ~siblings ctx indname args
    | _ -> false
  in
  classifies_here ||
  let has_erasable_content = has_erasable_content ~siblings in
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
