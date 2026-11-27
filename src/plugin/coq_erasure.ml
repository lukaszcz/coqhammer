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

let term_size = fold_coqterm (fun _ n _ -> n + 1) 0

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
            let mask =
              try
                term_index_mask ctx (index_formals_of formals params params_num)
              with _ -> List.map (fun _ -> false) indices
            in
            let exposed =
              List.map2
                (fun keep tm ->
                   if keep then expose_index siblings ctx tm else tm)
                mask indices
            in
            { result_head = Const indname; result_exposed = params @ exposed;
              result_fields = fields }
        end
    | None ->
        evaluated ()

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

   The count of an instance is an estimate of the symbols of the guard the
   translation emits once the instances on cycles are regular.  It reads the
   carrier, the payloads and the index patterns simplified, as the expansion
   does once it has instantiated them, but the walk instantiates no
   telescope, and a subterm the translation lifts to a symbol of its own is
   counted in full.  Nor is the count exact where neither applies: in the
   identifiers and connectives of the emitted guard, [Byte.byte] counts 1024
   against 1535 emitted, and the sixth link of a chain of enumerations with
   two payloads over the previous one 1268 against 1649.

   The walk reads the declarations and never the memo, so its verdict is a
   function of the instance and of [Defhash]: it does not depend on the
   instances classified before, on the order in which the translation meets
   them or on the stack.  The symbols of each node are also charged once to
   one allowance of the budget for the whole walk when the node is first
   visited, which bounds the walk itself: an expansion that meets instance
   after instance at distinct parameters, on no cycle, exhausts it.  So an
   instance is also regular when the nodes its walk visits hold more symbols
   than the budget, whatever its own count -- one whose expansion holds, at
   the typing atom, an instance on a large cycle.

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

(* The node of the instance [indname params] in [ctx]: the instance and its
   context slice in canonical form, so that the same instance under other
   binder names is the same node. *)
let expansion_key ctx indname params =
  let key =
    Hashing.canonical_key (context_slice ctx params)
      (mk_long_app (Const indname) params)
  in
  (Hashing.key_context key, Hashing.key_term key)

(* The symbols of the typing atom [$HasType(x, ty)]. *)
let atom_symbols ty = 2 + term_size ty

(* The walk from the instance [indname params] in [ctx] of class [cls].  The
   functions [guard] and [formula] follow [Coq_transl.make_guard] and
   [Coq_transl.prop_to_formula], a binder whose type is a proposition being a
   premise and any other binder a guarded quantifier, and the expansion of a
   node follows [Coq_transl.expand_guard_leaf], which simplifies the carrier,
   the payloads and the index patterns.  A formula that is neither a
   quantifier nor a connective is an atom of as many symbols as its term.
   The subject of a guard, an index and an erased proof count one symbol
   each: they are variables of the walk, which instantiates no telescope. *)
let walk_expansion ~siblings ctx indname params cls =
  let budget = opt_guard_expansion_budget in
  let saturate n = min n (budget + 1) in
  let nodes = Hashtbl.create 17 in
  let stack = ref [] in
  let visited = ref 0 in
  let charged = ref 0 in
  (* The class of the instance at [ty] when [Coq_transl.expanded_occurrence]
     expands a guard there, before the bounds. *)
  let expanded ctx ty =
    if opt_dependent_types then
      match (try saturated_occurrence ty with _ -> None) with
      | Some (indname, params, _) ->
          begin match classifiable_instance indname params with
          | Some instance ->
              begin match
                (try snd (unbounded_class ~siblings ctx indname instance)
                 with Not_classifiable | Failure _ -> CRegular)
              with
              | (CSubset _ | CEnum _ | CEmpty) as cls ->
                  Some (indname, params, cls)
              | CPropSingleton | CRegular -> None
              end
          | None -> None
          end
      | None -> None
    else
      None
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
    let emit n =
      own := saturate (!own + n);
      charged := !charged + n;
      if !charged > budget then raise Expansion_exhausted
    in
    let edge ctx ty indname params cls =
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
      edges := (target, atom_symbols ty) :: !edges
    in
    let rec guard ctx ty =
      match ty with
      | Prod (name, ty1, ty2) when not opt_type_lifting ->
          binder ctx name ty1;
          guard ((name, ty1) :: ctx) ty2
      | _ ->
          begin match expanded ctx ty with
          | Some (_, _, CEmpty) -> emit 1
          | Some (indname, params, cls) -> edge ctx ty indname params cls
          | None -> emit (atom_symbols ty)
          end
    and binder ctx name ty =
      emit 1;
      if check_prop ctx ty then formula ctx ty else guard ((name, ty) :: ctx) ty
    and formula ctx tm =
      match tm with
      | Prod (name, ty, body) | Quant (_, (name, ty, body)) ->
          binder ctx name ty;
          formula ((name, ty) :: ctx) body
      | App (App (Const c, x), y) when is_bin_logop c ->
          emit 1;
          formula ctx x;
          formula ctx y
      | App (Const "~", x) ->
          emit 1;
          formula ctx x
      | App (App (Const "$HasType", x), ty) ->
          emit (term_size x);
          guard ctx ty
      | _ ->
          emit (term_size tm)
    in
    let telescope formals args =
      List.fold_left (fun ctx arg -> arg :: ctx) (List.rev_append formals ctx) args
    in
    let equations eqs =
      List.iter (fun (_, pattern) -> emit (2 + term_size (simpl pattern))) eqs
    in
    begin match cls with
    | CSubset { carrier_idx; subset_args; prop_args; index_eqs; index_formals; _ } ->
        let ctx = telescope index_formals subset_args in
        emit (List.length prop_args + List.length index_eqs);
        guard ctx (simpl (snd (List.nth subset_args carrier_idx)));
        List.iter (fun (_, prop_ty) -> formula ctx (simpl prop_ty)) prop_args;
        equations index_eqs
    | CEnum { enum_constructors; enum_index_formals } ->
        (* [x = c(params, args) & ...] and its disjunction *)
        let tag = List.fold_left (fun n param -> n + term_size param) 4 params in
        List.iter
          (fun ctor ->
             let ctx = telescope enum_index_formals ctor.enum_args in
             emit (tag + List.length ctor.enum_args);
             List.iter (fun (_, payload_ty) -> formula ctx (simpl payload_ty))
               ctor.enum_payloads;
             equations ctor.enum_index_eqs)
          enum_constructors
    | CEmpty | CPropSingleton | CRegular ->
        emit 1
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
              (fun n (target, atom) ->
                 saturate
                   (n + if target.node_cyclic then atom else target.node_symbols))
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
   of the process.  The fields are computed only when the log is written. *)
let decision_log_warned = ref false

let log_decision fields =
  match Sys.getenv_opt "COQHAMMER_STAGE_R_LOG" with
  | Some path when path <> "" ->
      let line = String.concat "\t" (fields ()) ^ "\n" in
      begin try
        let channel = open_out_gen [Open_wronly; Open_append; Open_creat] 0o644 path in
        Fun.protect ~finally:(fun () -> close_out_noerr channel)
          (fun () -> output_string channel line; close_out channel)
      with Sys_error msg ->
        if not !decision_log_warned then begin
          decision_log_warned := true;
          Msg.warning
            ("the decision log COQHAMMER_STAGE_R_LOG=" ^ path ^
             " cannot be written (" ^ msg ^ "); its lines are dropped")
        end
      end
  | _ -> ()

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
   ([occurrence_class]). *)
let rec expansion_verdict ~siblings ctx indname params cls =
  let key = expansion_key ctx indname params in
  match Hashtbl.find_opt expansion_verdicts key with
  | Some verdict -> verdict
  | None ->
      let verdict =
        match
          (try walk_expansion ~siblings ctx indname params cls
           with Not_classifiable | Failure _ -> Expansion_bounded)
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
        begin match classifiable_instance indname params with
        | Some instance ->
            begin match
              (try snd (unbounded_class ~siblings ctx indname instance)
               with Not_classifiable | Failure _ -> CRegular)
            with
            | (CSubset _ | CEnum _) as cls ->
                expansion_verdict ~siblings ctx indname params cls
            | CEmpty | CPropSingleton | CRegular -> Expansion_bounded
            end
        | None -> Expansion_bounded
        end
  | None -> Expansion_bounded

(* [cls], the class of the instance [indname params] in [ctx] before the
   bounds, or [CRegular] when its [expansion_verdict] is a cycle or the
   budget.  The walk refreshes binders, and a classification consumes no
   fresh identifier beyond its own telescopes, so the verdict is computed
   with the identifiers returned: the numbering of a problem whose verdicts
   the bounds do not change is the one without them.  Nothing the walk builds
   escapes it but the declarations it converts first, which [Defhash.find]
   keeps with their identifiers.  A walk that cannot read a telescope changes
   nothing: the expansion then meets the same failure. *)
let bounded_class ~siblings ctx indname params cls =
  match cls with
  | (CSubset _ | CEnum _) when opt_guard_expansion_bounds ->
      let verdict =
        with_unique_ids_returned (fun () ->
          expansion_verdict ~siblings ctx indname params cls)
      in
      if verdict = Expansion_bounded then cls else CRegular
  | _ -> cls

let classify ~siblings ctx indname params =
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
        begin match Hashtbl.find_opt memo key with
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
