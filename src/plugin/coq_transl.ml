(* Translation from Coq to FOL *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Hh_term

(***************************************************************************************)
(* Adjust variable names *)

let adjust_varnames =
  let rename_abs n (vname, ty, body) =
    (string_of_int n ^ "_" ^ vname, ty, body)
  in
  map_coqterm0
    begin fun n ctx tm ->
      match tm with
      | Var(x) ->
        let i = int_of_string x - 1
        in
        let nthctx = List.nth ctx i
        in
        let vname = fst nthctx
        in
        Var(string_of_int (n - 1 - i) ^ "_" ^ vname)
      | Lam a ->
          Lam (rename_abs n a)
      | Prod a ->
          Prod (rename_abs n a)
      | Quant(op, a) ->
          Quant(op, rename_abs n a)
      | Let(value, a) ->
          Let(value, rename_abs n a)
      | Fix(cft, m, recargs, names, types, bodies) ->
          let names2 =
            List.rev
              (fst
                 (List.fold_left
                    (fun (acc, k) name -> ((string_of_int k ^ "_" ^ name) :: acc, k + 1))
                    ([], n)
                    names))
          in
          Fix(cft, m, recargs, names2, types, bodies)
      | _ ->
          tm
    end

(***************************************************************************************)
(* Adjust logical operators *)

let adjust_logops =
  map_coqterm
    begin fun ctx tm ->
      match tm with
      | App(Const(op), Lam a) when op = "!" || op = "?" ->
        Quant(op, a)
      | App(App(App(Const("="), ty), x), y) ->
        Equal(x, y)
      | _ ->
        tm
    end

(***************************************************************************************)
(* Caches of the declarations *)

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

(* The templates of the inverses of the declarations at their own parameters
   ([declaration_template]), by the name of the inductive: the template, the
   axioms of its translation, compacted, and the inductives whose structural
   theory that translation collected, which every use delivers again. *)
let declaration_templates :
      (string,
       Spec_rules.template option * (fol_axioms -> fol_axioms) * string list)
        Hashtbl.t =
  Hashtbl.create 64

type index_position = Data_position | Type_index | Not_stable

type family_cover = {
  fc_data : bool;
  fc_positions : index_position list;
  fc_cover : Spec_rules.candidate Spec_rules.cover;
}

(* The covers of the families of the declarations ([declaration_cover]), by
   the name of the inductive, kept as the templates are: the cover, the
   axioms of its translation, compacted, and the inductives whose
   structural theory that translation collected. *)
let declaration_covers :
      (string, family_cover * (fol_axioms -> fol_axioms) * string list)
        Hashtbl.t =
  Hashtbl.create 64

(* The number of covers computed since it was last read
   ([take_cover_count]). *)
let covers_computed = ref 0

(* The registered hypotheses, whose translations may state local facts
   ([register_hypotheses]), each with its position in the order of
   registration, the order of the context. *)
let local_hypotheses : (string, int) Hashtbl.t = Hashtbl.create 16

type local_fact_decision = {
  hd_family : string option;
  hd_record : string;
  hd_reason : string;
  hd_fact : (coqterm * int) option;
  hd_equalities : string list;
}

(* The decisions of [add_local_fact] on the registered hypotheses, by name,
   cleared with them by [reinit] and [cleanup]. *)
let local_fact_decisions : (string, local_fact_decision) Hashtbl.t =
  Hashtbl.create 16

(* The unconditional equalities among the registered hypotheses
   ([context_equalities]), collected on the first demand: a value derived
   from the registered hypotheses, which every function that changes them
   ([register_hypotheses], [reinit], [cleanup]) resets to [None]. *)
let local_equalities : (string * coqterm * coqterm) list option ref =
  ref None

(* The number of templates of local facts started since it was last read
   ([take_hyp_template_count]). *)
let hyp_templates_started = ref 0

(* The raw definitions that [reinit] adds to [Defhash], by name, for
   [fixpoint_siblings].  A raw term is the kernel term with its primitive
   projections expanded, its universes dropped and Prop and SProp merged, as
   [Hammer_main] encodes it, and holds no fresh identifier, which only its
   conversion mints: two raw values are equal exactly when the kernel terms
   agree but for what the translation does not tell apart either.  The table
   keeps alive the raw definitions of the entries already converted, which
   the callers of the prover path hold in their lists of premises anyway;
   [cleanup] drops it with [Defhash]. *)
let raw_defs : (string, hhdef) Hashtbl.t = Hashtbl.create 1024

(* The answers of [fixpoint_siblings], by the name of the definition. *)
let fixpoint_siblings_memo : (string, string option list) Hashtbl.t =
  Hashtbl.create 64

(* Everything remembered about the declarations rather than about the terms
   being translated: the erasure verdicts, the siblings of fixpoint blocks,
   [Coq_typing]'s constructorhood bits, the constructor telescopes, and the
   templates of the inverses and the covers of the families above.  None of
   the six records which [Defhash] entries it was read from -- an erasure
   verdict is keyed by occurrence, the
   siblings of a definition are a function of its raw definition and of its
   candidates' (an absent candidate is rejected), a constructorhood bit is a
   function of both the name's entry and its inductive's, a telescope is a
   function of the name's entry, and a template or a cover is read from the
   entries of the inductive, its constructors and every declaration their
   types mention -- so none of them can be invalidated selectively, and all
   six are dropped whole wherever the [Defhash] population changes: [reinit],
   [remove_def] and [cleanup].  They are cheap to rebuild and each is rebuilt
   lazily, on the first query that misses.

   Keeping any of them across such a change is not merely a stale answer: a
   constructorhood bit answered `no' because premise selection had not admitted
   the inductive yet, or a telescope of a declaration whose type a
   re-translation replaces, both feed rigid-clash pruning, where a wrong answer
   can prune a reachable branch. *)
let clear_declaration_caches () =
  Coq_erasure.clear ();
  Coq_typing.clear_constructor_hash ();
  Hashtbl.clear constructor_formals_hash;
  Hashtbl.clear declaration_templates;
  Hashtbl.clear declaration_covers;
  Hashtbl.clear fixpoint_siblings_memo

(***************************************************************************************)
(* Initialization *)

let reinit (lst : hhdef list) =
  let conv h =
    let def = Coq_convert.to_coqdef h in
    let def = coqdef_map adjust_varnames def in
    let def = coqdef_map adjust_logops def in
    if opt_simpl then
      coqdef_map simpl def
    else
      def
  in
  let rec add_defs lst =
    match lst with
    | h :: t ->
      let name = get_hhdef_name h in
      if not (Defhash.mem name) then
        begin
          Defhash.add_lazy ~source:h name (lazy (conv h));
          Hashtbl.replace raw_defs name h
        end;
      add_defs t
    | [] ->
        ()
  in
  log 1 "Reinitializing...";
  Hashtbl.clear local_hypotheses;
  Hashtbl.clear local_fact_decisions;
  local_equalities := None;
  (* The declaration caches are keyed on names and occurrences, not on the
     [Defhash] entries they were read through, so they are valid for one
     population of [Defhash] only.  [reinit] is where that population is
     established -- after [cleanup] for the prover path, but also on its own
     for the [Hammer_transl] diagnostics, which keep the translation caches
     across goals.  Two goals of one session may bind a hypothesis of the same
     name at different types, and a constant absent from the first goal's
     premises is classified as informative, and is not a constructor, until
     selection admits it. *)
  clear_declaration_caches ();
  let hastype_type = mk_fun_ty (Const("$Any")) (mk_fun_ty SortType SortProp) in
  begin
    try
      List.iter Defhash.add logop_defs;
      if opt_hastype then
        Defhash.add ("$HasType", Const("$HasType"), hastype_type, SortType)
    with _ -> ()
  end;
  add_defs lst

(* The raw value of the declaration [name] of the population, when it is a
   constant that is neither opaque nor a proof and both its type and its
   value can be encoded: encoding a primitive string or array raises, and the
   declared type of a constant whose value is a block of the owner's may hold
   one that the block does not, on which its conversion would raise.  Both
   are read with [peek_hhterm], so a lookup leaves the raw definition as it
   found it, its terms released by [Features.extract] or forced by a
   conversion. *)
let raw_value name =
  match Hashtbl.find_opt raw_defs name with
  | Some (Comb(Id "$Const", Id _), false, kind, ty, value, _)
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

(* [fixpoint_siblings c] are the constants defined as the other components of
   the fixpoint block that [c] is defined as, by component, or [[]] when the
   raw value of [c] is not [fun xs => fix_k B], or the same with [cofix], with
   at least two components in [B].  Component [k] is [None], and so is every
   component [j] that has no sibling.  The sibling at [j] is the constant that
   [Fixpoint c ... with s ...] declares, in [c]'s module under the name [s]
   that [B] binds at [j], and it is accepted only when its raw value is
   [fun xs => fix_j B], the raw value of [c] with [j] in place of [k] and
   nothing else differing.  Neither of the two is opaque or a proof.  Nothing
   is inferred from a name alone: a block written inside one definition has
   no sibling, and a constant only named like a binder is rejected.  A
   function of [raw_defs], memoized in [fixpoint_siblings_memo]. *)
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
  match Hashtbl.find_opt fixpoint_siblings_memo name with
  | Some siblings -> siblings
  | None ->
     let siblings = find () in
     Hashtbl.add fixpoint_siblings_memo name siblings;
     siblings

let fixpoint_block_counts siblings =
  let components = List.length siblings in
  let constants = 1 + List.length (List.filter Option.has_some siblings) in
  (components, constants, components - constants)

(* The line
   [mutual_block<TAB><name><TAB>components=<n><TAB>with=<c><TAB>without=<o>]
   of the decision log where the value of the definition [name] is a
   fixpoint or cofixpoint block of at least two components
   ([fixpoint_siblings]), whatever the setting of Hammer MutualFixpoints:
   its components, those that are constants and the others
   ([fixpoint_block_counts]).  [is_value] says whether the block met is the
   value of [name]; it is asked only when the log is written. *)
let log_mutual_block name ~is_value =
  Coq_erasure.log_optional_decision (fun () ->
    if not (is_value ()) then None
    else
      match fixpoint_siblings name with
      | [] -> None
      | siblings ->
         let (components, constants, others) =
           fixpoint_block_counts siblings
         in
         Some ["mutual_block"; name;
               "components=" ^ string_of_int components;
               "with=" ^ string_of_int constants;
               "without=" ^ string_of_int others])

(* The siblings the reader of constructor result indices binds the other
   components of a block to: those of [fixpoint_siblings] with [Hammer
   MutualFixpoints] set, none with it unset, where a reading through another
   component falls back to the index as written. *)
let index_siblings name =
  if !opt_mutual_fixpoints then fixpoint_siblings name else []

(* Whether the inductive whose arity is [arity] is a [Prop]-sorted family:
   the dispatch of its translation ([add_def_axioms]) between the axioms of
   a [Prop]-sorted family and those of a data family, which its generic
   inverse, its cover, its rules and the local facts in it follow. *)
let prop_family arity = Coq_typing.check_type_target_is_prop arity

(* Raises the error of a broken invariant of the translation. *)
let internal_error msg =
  raise (Hammer_errors.HammerError ("internal translation error: " ^ msg))

(***************************************************************************************)
(* Axioms monad *)

(* the second element is a function which given a list of axioms
   prepends to it a fixed list of axioms (in time proportional to the
   prepended list) and returns the result *)
type 'a axioms_monad = 'a * (fol_axioms -> fol_axioms)

let return tm = (tm, fun axs -> axs)
let bind (x, mk1) f =
  let (y, mk2) = f x
  in
  (y, (fun axs -> mk2 (mk1 axs)))

let (>>=) = bind
let (>>) m1 m2 = bind m1 (fun _ -> m2)
let lift f m = m >>= fun x -> return (f x)

(* [f] over [lst], left to right *)
let rec mapM f lst =
  match lst with
  | [] -> return []
  | h :: t ->
     f h >>= fun r ->
     mapM f t >>= fun rs ->
     return (r :: rs)

let listM_nth lst n =
  let rec hlp i selected lst =
    match lst with
    | [] ->
       begin
         match selected with
         | Some r -> return r
         | None -> failwith "listM_nth"
       end
    | h :: t ->
       h >>= fun r ->
       hlp (i + 1) (if i = n then Some r else selected) t
  in
  hlp 0 None lst

let add_axiom ax =
  log 3 ("add_axiom: " ^ fst ax);
  ((), fun axs ->
    debug 1 (fun () ->
      if List.exists (fun ax2 -> fst ax2 = fst ax) axs then
        failwith ("duplicate axiom name: " ^ fst ax));
    ax :: axs)

let extract_axioms m = (snd m) []

(* general axioms for any Coq translation *)
let coq_axioms = [
  ("_HAMMER_COQ_TRUE", Const("$True"));
  ("_HAMMER_COQ_FALSE", App(Const("~"), Const("$False")));
  ("_HAMMER_COQ_TYPE_TYPE", mk_hastype (Const("Type")) (Const("Type")))
] @
  if opt_set_to_type then
    []
  else
    [
      ("_HAMMER_COQ_SET_TYPE", mk_hastype (Const("Set")) (Const("Type")));
      ("_HAMMER_COQ_SET_SUB_TYPE",
       mk_forall "X" type_any
         (mk_impl
            (mk_hastype (Var("X")) (Const("Set")))
            (mk_hastype (Var("X")) (Const("Type")))))
    ]

(***************************************************************************************)
(* Coqterms hash *)

(* Cached translations use a difference list for their side axioms.  Leaving
   that composition unevaluated retains a shared expression DAG; repeated
   instance reuse can expand it many times when the enclosing declaration is
   finally extracted.  Freeze and validate each cache miss once. *)
let compact_axioms (tm, mk) =
  let axioms = compose_axioms [mk []] in
  (* [axioms @ []] is [axioms], so serving the empty tail without copying lets
     [extract_axioms] read a compacted bundle in constant time.  Cached bundles
     are extracted whole on every replay, which would otherwise allocate a
     throwaway copy of the entire axiom list per cache hit. *)
  (tm, fun tail -> if tail == [] then axioms else axioms @ tail)

let coqterm_hash = Hashing.create ~compact:compact_axioms lift

(* Nested anonymous lifts have no definition-style axiom name of their own.
   Keep the enclosing declaration while translating so their structural case
   dependencies are delivered with the declaration that introduced them. *)
let translation_owner = ref ""

(* The number of lifts minted so far whose symbol is not determined by the
   canonical form of the lifted term in its context, so that two conversions
   of one term need not give one symbol: a proposition in term position, a
   [let] and a cast are lifted to a symbol of their own at every conversion,
   and a case over a proof, or with a free proof variable, is cached under a
   key of its occurrence ([case_occurrence_key]).  [add_membership_bridge]
   reads it. *)
let unshared_lifts = ref 0

let unshared_lift_name prefix =
  incr unshared_lifts;
  prefix ^ unique_id ()

(* The ordinal separates erased proof-case occurrences within one declaration.
   Structurally identical occurrences at the same ordinal in other declarations
   may still share a cached lift, avoiding owner-specific cache growth. *)
let proof_case_counter = ref 0

let fresh_proof_case_key () =
  incr proof_case_counter;
  incr unshared_lifts;
  "$proof-case\000" ^ string_of_int !proof_case_counter

let case_occurrence_key ctx tm =
  match Coq_erasure.case_proof_dependencies ctx tm with
  | None -> fresh_proof_case_key ()
  | Some [] -> ""
  | Some proof_dependencies ->
     incr unshared_lifts;
     !translation_owner ^ "\000" ^ String.concat "\000" proof_dependencies

(* Split equations are meaningful together with the structural theory of the
   type they inspect.  Keep that semantic dependency separately from ordinary
   premise selection so [get_axioms] can deliver it unconditionally. *)
module Case_dependencies = struct
  let table = Hashtbl.create 128
  let clear () = Hashtbl.clear table
  let add owner indname =
    let previous = try Hashtbl.find table owner with Not_found -> [] in
    if not (List.mem indname previous) then
      Hashtbl.replace table owner (indname :: previous)
  let find owner = try Hashtbl.find table owner with Not_found -> []
  let mem owner indname = List.mem indname (find owner)
  let remove owner = Hashtbl.remove table owner
end

(* Hash-consed lifts replay their exact case dependencies on cache hits.  A
   scoped collector records dependencies while constructing a cache miss;
   nested lifts propagate their dependencies to the enclosing cached lift. *)
module Lift_owners = struct
  (* Availability belongs to a (symbol, declaration) pair.  One cached lift may
     be replayed into several declarations; recording only its last owner makes
     schema reuse depend on which declaration happened to be translated last.

     The table is keyed by owner and holds that owner's symbol set, so
     [remove_def] can drop one declaration's whole ownership in one step: the
     [remove_def] + [reinit] diagnostics keep the translation caches, and an
     ownership pair surviving a re-declaration would authorize schema reuse
     that a fresh process would not perform. *)
  let table : (string, (string, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 128
  let clear () = Hashtbl.clear table
  let add name owner =
    if owner <> "" then
      let symbols =
        match Hashtbl.find_opt table owner with
        | Some symbols -> symbols
        | None ->
           let symbols = Hashtbl.create 16 in
           Hashtbl.add table owner symbols;
           symbols
      in
      Hashtbl.replace symbols name ()
  let mem name owner =
    match Hashtbl.find_opt table owner with
    | Some symbols -> Hashtbl.mem symbols name
    | None -> false
  let remove owner = Hashtbl.remove table owner
end

module Lift_dependencies = struct
  let table = Hashtbl.create 128
  let collectors = ref []
  let clear () = Hashtbl.clear table; collectors := []
  let record indname =
    match !collectors with
    | dependencies :: _ -> dependencies := indname :: !dependencies
    | [] -> ()
  let find name = try Hashtbl.find table name with Not_found -> []
  (* bound tentatively ([Hashing.bind_tentatively]): a dropped trial
     ([Hashing.tentative_lifts]) takes the dependencies it added with it,
     those it added to a shared symbol such as [$_arrow] included *)
  let add name dependencies =
    let previous = find name in
    Hashing.bind_tentatively table name
      (Hhlib.sort_uniq String.compare (dependencies @ previous))
end

(* Translation normally records ownership and structural delivery eagerly.
   Schema applications are exceptional: their translated arity decides whether
   they may be used at all.  Capture these side effects while checking such an
   application, then either commit all of them with its axiom bundle or discard
   all of them on fallback. *)
module Translation_effects = struct
  type delivery =
    | Case_dependency of string * string
    | Lift_owner of string * string

  let collectors = ref []

  let is_applied = function
    | Case_dependency(owner, indname) -> Case_dependencies.mem owner indname
    | Lift_owner(name, owner) -> Lift_owners.mem name owner

  let apply = function
    | Case_dependency(owner, indname) -> Case_dependencies.add owner indname
    | Lift_owner(name, owner) -> Lift_owners.add name owner

  let record delivery =
    match !collectors with
    | effects :: _ -> effects := (delivery, is_applied delivery) :: !effects
    | [] -> apply delivery

  let case_dependency owner indname =
    if owner <> "" then record (Case_dependency(owner, indname))

  let lift_owner name owner =
    if owner <> "" then record (Lift_owner(name, owner))

  let capture make =
    let effects = ref [] in
    let previous = !collectors in
    collectors := effects :: previous;
    let result =
      Fun.protect ~finally:(fun () -> collectors := previous) make
    in
    (result, List.rev !effects)

  let commit effects = List.iter (fun (delivery, _) -> record delivery) effects

  let unchanged effects =
    List.for_all
      (fun (delivery, was_applied) -> is_applied delivery = was_applied)
      effects
end

(* Delivers the structural theory of the inductives [dependencies] with what
   is being translated: to the declaration being translated, and to the lift
   being built around it, if any. *)
let deliver_dependencies dependencies =
  List.iter
    (fun dependency ->
       Translation_effects.case_dependency !translation_owner dependency;
       Lift_dependencies.record dependency)
    dependencies

(* [make ()] with the inductives whose structural theory it delivers, which
   the lifts it builds record ([deliver_dependencies]), collected rather than
   passed on. *)
let collecting_dependencies make =
  let dependencies = ref [] in
  let previous_collectors = !(Lift_dependencies.collectors) in
  Lift_dependencies.collectors := dependencies :: previous_collectors;
  let result =
    Fun.protect
      ~finally:(fun () -> Lift_dependencies.collectors := previous_collectors)
      make
  in
  (result, !dependencies)

(* [make] sets [reuses_lift] when the value it returns reuses a lift symbol
   that is already registered -- a replayed cache entry, or a schema applied to
   a matching substitution -- instead of minting one of its own.  The
   distinction decides who owns the structural theory collected while [make]
   ran.  When a lift is minted, those dependencies are properties of the lifted
   term itself and belong to the new symbol permanently.  When a symbol is
   reused they are properties of THIS occurrence only -- typically of
   converting the substitution arguments -- and attaching them to the shared
   symbol would deliver inversion and discrimination theory for inductives the
   symbol never inspects to every later user of it.

   Either way the occurrence itself needs the union of the symbol's recorded
   theory and its own dependencies; in the minting case [add] followed by
   [find] computes exactly that union, so one expression serves both and only
   the [add] is suppressed on reuse. *)
let with_lift_dependencies ?reuses_lift make =
  let (result, dependencies) = collecting_dependencies make in
  let reused =
    match reuses_lift with
    | Some flag -> !flag
    | None -> false
  in
  let delivered =
    match flatten_app (fst result) with
    | Const name, _
         when String.length name >= 2 && String.sub name 0 2 = "$_" ->
       if reused then
         Hhlib.sort_uniq String.compare
           (dependencies @ Lift_dependencies.find name)
       else begin
         (* [add] stores the sorted union with what the symbol already had,
            so its entry is the union this occurrence must deliver. *)
         if dependencies <> [] then
           Lift_dependencies.add name dependencies;
         Lift_dependencies.find name
       end
    | _ -> Hhlib.sort_uniq String.compare dependencies
  in
  deliver_dependencies delivered;
  result

(* A translation made on trial: a schema application whose translated arity
   decides whether it may be used, or a membership bridge, which is dropped
   when building it mints an unshared lift.  [speculate_translation make]
   runs [make] with the structural dependencies it collects and the ownership
   and case-dependency effects it records held back, and returns its result
   with the speculation.  [commit_speculation] delivers what was held back, as
   if [make] had run outside the speculation: a speculation within another
   delivers to the enclosing one, which delivers it in turn when it is
   committed.  [discard_speculation] drops it,
   and the caller drops the result, so no axiom of the discarded translation is
   emitted and none of its deliveries is made; it also gives back the
   proof-case ordinals the translation consumed, so that the keys of the later
   proof cases of the declaration do not depend on it, where no ordinal was
   consumed since [make] returned, or every one consumed since was given
   back: an ordinal that a later translation took is not given back.  The
   ordinals of such a discarded translation stay taken, so the numbering
   has a gap there and stays a function of what the declaration
   translates.

   What the discarded translation added to the translation caches stays: the
   cache entries, the registered lifts, the lift dependencies it recorded, of
   the symbols it minted and of the shared [$_arrow] of the arrow types it
   cached, and the [Defhash] definitions of its [$_let_] symbols.  They
   describe the symbols themselves and the cached arrow types, and a later
   cache hit may serve such a symbol, so the fresh identifiers the
   translation consumed are not given back either.  A later proof case of
   the declaration at a given-back ordinal may hit a case lift the discarded
   translation cached under it, as a proof case at the same ordinal in
   another declaration may.  Two scopes are
   exceptions.  A translation made within [Hashing.without_registrations]
   keeps its cache entries but not its registered lifts: a later
   translation may be served one of its symbols, and no later lift is
   linked to one.  One made within [Hashing.tentative_lifts] keeps none of
   the first three where its caller retracts it: its cache entries,
   registered lifts and lift dependencies go, and no later translation is
   served one of its symbols or delivered one of its dependencies. *)
type speculation = {
  spec_dependencies : string list;
  spec_effects : (Translation_effects.delivery * bool) list;
  spec_proof_cases : int;
  spec_proof_cases_after : int;
}

let speculate_translation make =
  let dependencies = ref [] in
  let proof_cases = !proof_case_counter in
  let previous_collectors = !(Lift_dependencies.collectors) in
  Lift_dependencies.collectors := [dependencies];
  let (result, effects) =
    Fun.protect
      ~finally:(fun () -> Lift_dependencies.collectors := previous_collectors)
      (fun () -> Translation_effects.capture make)
  in
  (result,
   { spec_dependencies = Hhlib.sort_uniq String.compare !dependencies;
     spec_effects = effects;
     spec_proof_cases = proof_cases;
     spec_proof_cases_after = !proof_case_counter })

let discarded_speculations = ref 0
let discarded_speculation_effects = ref 0

let discard_speculation speculation =
  if not (Translation_effects.unchanged speculation.spec_effects) then
    raise (Hammer_errors.HammerError
             "internal translation error: rejected schema candidate leaked effects");
  if !proof_case_counter = speculation.spec_proof_cases_after then
    proof_case_counter := speculation.spec_proof_cases;
  let count =
    List.length speculation.spec_dependencies +
    List.length speculation.spec_effects
  in
  if count > 0 then begin
    incr discarded_speculations;
    discarded_speculation_effects := !discarded_speculation_effects + count
  end

let speculation_stats () =
  (!discarded_speculations, !discarded_speculation_effects)

let commit_speculation speculation =
  Translation_effects.commit speculation.spec_effects;
  List.iter Lift_dependencies.record speculation.spec_dependencies

(* A lift symbol as [Hashing.register_lift]/[Hashing.find_lift_link] mint it:
   a kind prefix followed by a [unique_id] of digits.  Axioms derived from a
   lift's definition append a [$]-separated suffix ([$term], [$lower],
   [$upper], [$link], [$<constructor>]), so the defining symbol is the axiom
   name truncated at the first [$] after the prefix.  Only the kinds that emit
   link equations are recognized: they are the ones whose symbols a later
   occurrence can be offered for reuse, which is what ownership decides.  Of
   those, [Lift_owners] is today queried for lambda lifts only. *)
let defined_lift_symbol axname =
  let matches prefix =
    Hhlib.string_begins_with axname prefix &&
    String.length axname > String.length prefix
  in
  let prefix =
    if matches "$_lam_" then Some "$_lam_"
    else if matches "$_type_" then Some "$_type_"
    else None
  in
  match prefix with
  | None -> None
  | Some prefix ->
     let start = String.length prefix in
     let stop =
       try String.index_from axname start '$' with Not_found -> String.length axname
     in
     if stop = start then None else Some (String.sub axname 0 stop)

(* Replaying a cached bundle into a declaration makes available not only its
   head symbol but the definition axioms of every lift nested inside it, so
   every symbol the bundle defines is owned by the current declaration.
   Without this a later instance of a nested lift is refused reuse and mints a
   duplicate symbol plus a link equation -- sound, but it defeats the sharing.
   Costs one O(bundle) pass over the axiom list per cache hit. *)
let record_bundle_owners value =
  List.iter
    (fun (axname, _) ->
       match defined_lift_symbol axname with
       | Some name -> Translation_effects.lift_owner name !translation_owner
       | None -> ())
    (extract_axioms value)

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
              Coq_erasure.has_erasable_content
                ~siblings:index_siblings ctx ty ->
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

(* The occurrence parameters, indices and class of a type [ty] at which
   [guard_leaf] expands a guard, or [None] for a type it states by the typing
   atom: the [Coq_erasure.guard_occurrence] of [classify], which
   [Coq_erasure.walk_expansion] reads with the class before the bounds.  An
   inductive, constructor or telescope which is unavailable or malformed
   simply carries no refinement structure, and such a leaf legitimately
   degrades to plain typing.  [Coq_erasure.saturated_occurrence] decides exact
   saturation, which the case path reads too: a partial family application is
   a type former and must retain its complete ordinary typing atom.  It fixes
   the siblings through which [classify] reads constructor indices to
   [index_siblings], so that [guard_leaf], [enum_alternatives] and
   [add_membership_bridge] read one class of an occurrence.  [memoized] is
   passed to [Coq_erasure.classify]. *)
let expanded_occurrence ?memoized ctx ty =
  Option.map (fun (_, params, indices, cls) -> (params, indices, cls))
    (Coq_erasure.guard_occurrence
       (Coq_erasure.classify ?memoized ~siblings:index_siblings) ctx ty)

(* The stack of the types whose guards [guard_leaf] is expanding, innermost
   first, each as the canonical form of the type in the slice of the context
   it depends on.  [guard_leaf] pushes a type before it expands the guard and
   pops it when the expansion returns or raises, so the stack is empty
   whenever no guard is being expanded, and in particular between two
   translations.  The type is the one written at the guard: without the
   bounds, a type that reaches itself through a let whose value is a type,
   in its own payload, is not cut by the stack, since the variable of the
   let stands for a symbol minted at each conversion ([guard_leaf]). *)
let expanding_guards = ref []

(* The key of [ty] in [ctx] on [expanding_guards].  The canonical form
   refreshes the binders of the type, which consumes fresh identifiers, and a
   guard is looked up at every expanded occurrence whatever the switches, so
   the key is computed with the identifiers returned: the numbering of a
   problem does not depend on how often a guard is looked up.  The key holds
   none of them, [Hashing.canonical] giving every binder a canonical name, and
   a key is only compared; a false match would anyway make the guard the
   typing atom, which states the same membership. *)
let guard_key ctx ty =
  with_unique_ids_returned (fun () ->
    let key = Hashing.canonical_key (Coq_erasure.context_slice ctx [ty]) ty in
    (Hashing.key_context key, Hashing.key_term key))

(* The [guard_key]s of the types whose membership bridge was asked for while
   the guard at the type was being expanded.  The bridge built there states
   the membership by the typing atom that [expanding_guards] puts in place of
   the expansion, and the bridge of the type is that tautology whenever it is
   first asked for there.  Every building of the bridge of such a type
   expands its guard and asks for the bridge again, so the type is recorded
   as soon as its bridge exists, whichever occurrence asks for it first.

   With [opt_guard_expansion_bounds] set, a type whose bridge its own
   expansion asks for through the walk of [Coq_erasure.walk_expansion] is on
   a cycle and regular: [L] of [Inductive L := l0 | l1 : inhabited L -> L]
   has the typing atom as its guard, and no bridge.  An entry is recorded
   there in two cases only.  The first is the re-entry that [expanding_guards]
   cuts, at the guarded term substituted into a payload, which is the subject
   of a subset: the lifted match of [{b : bool | if b then True else False}]
   converts the type of its scrutinee.  The subject of an enumeration occurs
   in its constructor tags alone, which hold no guard, so the enumerations
   that [membership_atom] asks about are never recorded so.  The second is a
   type that the walk could not read, whose failed walk answers bounded
   ([Coq_erasure.expansion_verdict]).  With the bounds unset, every type that
   occurs as a term in its own payload is recorded, [L] among them.  The
   table is kept as a guard of [membership_atom] that does not depend on the
   walk.  Kept with the cache of the bridges, [coqterm_hash], and bound
   tentatively as its entries are ([Hashing.bind_tentatively]): a dropped
   trial ([Hashing.tentative_lifts]) takes the types it recorded with it,
   so that a later [membership_atom] at such a type builds the bridge as
   the problem without the trial does. *)
let reentrant_memberships = Hashtbl.create 17

(* The name of the conjecture of a problem: the declaration of the goal. *)
let conjecture_name = "_HAMMER_GOAL"

(* The number of alternatives of the guard of a binder at [ty] in [ctx] when
   [guard_leaf] expands it as an enumeration: one disjunct per constructor,
   the index equations of a constructor of an indexed type being conjuncts of
   its disjunct.  The classification is read with the fresh identifiers
   given back: the number holds none of them. *)
let enum_alternatives ctx ty =
  match ty with
  | Prod(_) -> None
  | _ ->
     with_unique_ids_returned (fun () ->
       match expanded_occurrence ctx ty with
       | Some (_, _, Coq_erasure.CEnum enum) ->
          Some (List.length enum.Coq_erasure.enum_constructors)
       | _ -> None)

(* A guarded binder of the leading prefix of a statement or of the type of an
   applied typing ([statement_prefix], [applied_prefix]): its name, its
   context, which holds it, its type, the guard [make_guard] made for it,
   whether making that guard minted a lift that the cache does not share
   ([unshared_lifts]), and the [enum_alternatives] of the guard.  The
   alternatives are read only when [prefix_formula] asks for them, after the
   guard is made, so that the classification is the one the guard read,
   which its memo serves. *)
type prefix_binder = {
  binder_name : string;
  binder_context : coqcontext;
  binder_type : coqterm;
  binder_guard : fol;
  binder_unshared : bool;
  binder_alternatives : int option Lazy.t;
}

(* A link of a leading prefix, outermost first: a premise, a proposition, by
   its formula, or a guarded binder. *)
type prefix_link =
  | Prefix_premise of fol
  | Prefix_binder of prefix_binder

(* The formula of the prefix [links] over [body]: each premise an antecedent,
   each binder universally quantified with its guard as an antecedent. *)
let assemble_prefix links body =
  List.fold_right
    (fun link body ->
       match link with
       | Prefix_premise premise -> mk_impl premise body
       | Prefix_binder binder ->
          mk_forall binder.binder_name type_any
            (mk_impl binder.binder_guard body))
    links body

(* The product of the alternatives of the binders of the prefix [links]: the
   factor by which their expanded enumeration guards, as antecedents,
   multiply the clauses of the formula.  It saturates at [max_int]. *)
let prefix_product links =
  List.fold_left
    (fun product -> function
       | Prefix_binder { binder_alternatives = lazy (Some n); _ } ->
          if n > 0 && product > max_int / n then max_int else product * n
       | Prefix_binder _ | Prefix_premise _ -> product)
    1 links

(* The line [atoms<TAB><axiom><TAB><product>] of the decision log for an
   axiom whose leading prefix states guards by their typing atoms
   ([prefix_formula]). *)
let log_prefix_atoms axiom = function
  | Some product ->
     Coq_erasure.log_decision
       (fun () -> ["atoms"; axiom; string_of_int product])
  | None -> ()

(***************************************************************************************)
(* Inversion axioms for inductive types *)

(* The variables of the indices of the type [ty] in [ctx] that solve a
   constructor argument of the guard [guard_leaf] expands at [ty]
   ([expanded_occurrence]): the expansion states such an argument by the
   index, with no guard of its own.  No variable for a guard that is the
   typing atom.  The class is read with the fresh identifiers given back and
   without the memo, so that the guard at [ty], made after it, classifies
   the type as it would alone. *)
let solving_index_vars ctx ty =
  with_unique_ids_returned (fun () ->
    let (indices, positions) =
      match expanded_occurrence ~memoized:false ctx ty with
      | Some (_, indices, Coq_erasure.CEnum enum) ->
         (indices,
          List.concat_map
            (fun ctor -> List.map snd ctor.Coq_erasure.enum_solved)
            enum.Coq_erasure.enum_constructors)
      | Some (_, indices, Coq_erasure.CSubset { solved; _ }) ->
         (indices, List.map snd solved)
      | Some (_, _, (Coq_erasure.CEmpty | Coq_erasure.CPropSingleton |
                     Coq_erasure.CRegular))
      | None ->
         ([], [])
    in
    List.concat_map
      (fun pos -> get_free_varnames (List.nth indices pos)) positions)

(* Whether Hammer InversionGuardOmission is in force: it omits guards only
   with dependent types. *)
let inversion_omits_guards () =
  !opt_inversion_guard_omission && opt_dependent_types

(* Whether an inversion axiom in [ctx] over the variables [vars], the
   subject last, states the guard of the informative variable [name] of
   [vars]: the subject's always, and without Hammer InversionGuardOmission
   any other.  With it, only the guard of an index that solves an argument in
   the expanded guard of the subject ([solving_index_vars]): the expansion
   reads the index as typed and the consequent states the guard of the
   argument, so the axiom without that guard would derive it of every
   object.  A variable of propositional type is always a premise. *)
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

(* The following mutually recursively defined functions return
   (coqterm axioms_monad) or (unit axioms_monad). *)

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

(* Per-translation WF-recursion marker.  Proof-only erasure sets it before
   falling back whenever an Acc/proof-recursive path would otherwise emit an
   unsafe unconditional equation. *)
let wf_mark = ref false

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
      (try not (Coq_typing.check_prop ctx ty) with _ -> false)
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
  try clash u t with _ -> false

(***************************************************************************************)
(* Lambda-lifting, fix-lifting and case-lifting *)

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
    Coq_erasure.has_term_equation body
  in
  close_formula mk_eqv
  >>=
  (fun tm -> add_axiom (mk_axiom axname tm))
  >>
  begin
    if term_eq then
      close_formula (fun _ -> mk_eq lhs body) >>=
      (fun tm -> add_axiom (mk_axiom (axname ^ "$term") tm))
    else
      return ()
  end
  >>
  convert (List.rev fvars) (mk_long_app (Const(name)) (mk_vars fvars))

and lambda_lifting wf_fix_names axname name fvars lvars1 tm =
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
     fix_lifting wf_fix_names axname name fvars lvars body2
  | Case(_) ->
     case_lifting wf_fix_names axname name fvars lvars body2
  | _ ->
     emit_definition_equation axname name fvars lvars body2

and fix_lifting wf_fix_names axname dname fvars lvars tm =
  debug 3 (fun () -> print_header "fix_lifting" tm (fvars @ lvars));
  match tm with
  | Fix(cft, k, recargs, names, types, bodies) ->
      let fix_pref = "$_fix_" ^ unique_id () ^ "_"
      in
      let names1 = List.map ((^) fix_pref) names
      in
      (* Whether the block is the value of the definition being
         translated. *)
      let is_value () =
        axname <> "" && fvars = [] &&
        dname = !translation_owner && Defhash.mem dname &&
        coqdef_value (Defhash.find dname) = mk_long_lam lvars tm
      in
      (* Such a block has its line in the decision log, once for each
         translation of the definition, whatever the switch below. *)
      log_mutual_block dname ~is_value;
      (* With Hammer MutualFixpoints, when the block is the value of the
         definition being translated, a component that has a sibling
         constant is named by it and not lifted: the sibling's own bundle
         states its equations. *)
      let siblings =
        if !opt_mutual_fixpoints && is_value () then
          fixpoint_siblings dname
        else
          []
      in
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
      let prep body =
        List.fold_left (fun tm (name, value) -> simple_subst name value tm) body env
      in
      List.iteri
        (fun j (name2, ty) ->
          let ty2 = mk_long_prod fvars (mk_long_prod lvars ty)
          in
          if sibling j = None then
            try
              Defhash.add
                (Coq_erasure.closed_definition name2 (Const(name2)) ty2)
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

and case_lifting wf_fix_names axname0 name0 fvars lvars tm =
  debug 3 (fun () -> print_header "case_lifting" tm (fvars @ lvars));
  let dependency_owner =
    let prefix = "$_def_" in
    if String.length axname0 >= String.length prefix &&
       String.sub axname0 0 (String.length prefix) = prefix
    then String.sub axname0 (String.length prefix)
           (String.length axname0 - String.length prefix)
    else if axname0 <> "" then axname0 else !translation_owner
  in
  let get_case_type_args indty rt params_num =
    let args = Coq_typing.get_type_args indty
    in
    let rec pom n tm =
      match tm with
      | Lam(_, ty, body) ->
        if n = 0 then
          let (_, tyargs) = flatten_app ty in
          tyargs
        else
          pom (n - 1) body
      | _ ->
         internal_error
           ("case return predicate is not eta-long: " ^ string_of_coqterm tm)
    in
    let n = List.length args
    in
    if n < params_num then
      internal_error
        ("case predicate has fewer arguments than its parameters: " ^ string_of_coqterm rt)
    else
      pom (n - params_num) rt
  in
  let get_case_scrutinee_type indty rt params_num =
    let rec pom n tm =
      match tm with
      | Lam(_, ty, body) ->
         if n = 0 then ty else pom (n - 1) body
      | _ ->
         internal_error "normalized case return predicate is not eta-long"
    in
    let n = List.length (Coq_typing.get_type_args indty) in
    if n < params_num then
      internal_error "normalized case predicate has fewer arguments than its parameters"
    else
      pom (n - params_num) rt
  in
  let get_params indty rt params_num =
    let tyargs = get_case_type_args indty rt params_num in
    if List.length tyargs < params_num then
      internal_error
        ("case predicate has fewer type arguments than its parameters: " ^
         string_of_coqterm rt)
    else
      Hhlib.take params_num tyargs
  in
  let rec get_branch cname cstrs brs =
      match cstrs, brs with
      | c :: cstrs2, b :: brs2 ->
         if c = cname then b else get_branch cname cstrs2 brs2
      | _ -> internal_error "case branch does not match constructor telescope"
    in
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
    in
    let subst_proof_args base_ctx args body =
      subst_telescope_args base_ctx args body
        (fun ctx _ ty ->
           if Coq_typing.check_prop ctx ty then Some (mk_proof_cast ty) else None)
    in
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
    in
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
    in
    (* The preparation every case branch shares, whichever equation shape the
       branch ends up in: the constructor telescope is refreshed away from the
       enclosing context, the arguments the occurrence indices ford are
       instantiated, the proof payloads of the branch body are erased and the
       constructor pattern is built from the resulting spine.  [indices] and
       [informative] are empty when the occurrence exposes no index telescope,
       which simply fords nothing. *)
    let prepare_case_branch vars indname params params_num constrs branches
        indices informative cname =
      let (n, branch) = get_branch cname constrs branches in
      let (patterns, args0) =
        Coq_erasure.constructor_index_data ~siblings:index_siblings
          params params_num cname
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
        let subst_solved tm =
          List.fold_left
            (fun tm (name, value) ->
               if var_occurs name tm then substvar name value tm else tm)
            tm solved
        in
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
    in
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
    in
    let is_acc_ind indname = Coq_stdnames.is_init_wf "Acc" indname in
    let collapse_prop_singleton vars indname constrs params params_num branches =
      match constrs, branches with
      | [cname], [(n, branch)] ->
         let (_, args) =
           Coq_erasure.constructor_index_data ~siblings:index_siblings
             params params_num cname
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
    let case_index_formals indty params params_num =
      Coq_erasure.index_formals_of
        (Coq_typing.get_type_args indty) params params_num
    in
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
    in
    let emit_equation ?premise axname vars lhs rhs is_prop =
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
    in
    let emit_leaf ?premise axname vars lhs body =
      let ctx = List.rev vars in
      emit_equation ?premise axname vars lhs body (Coq_typing.check_prop ctx body)
    in
    (* A propositional match denotes a formula, not a program value.  Its
       lifted predicate is bounded from below by all branches and from above
       by one constructor branch; the inhabitation guard keeps both bounds
       vacuous on junk values and empty propositions. *)
    let emit_prop_case axname vars lhs indname indty params params_num
        constrs matched_term branches =
      let ctx = List.rev vars in
      let scrutinee, scrutinee_ty =
        match matched_term with
        | Var name ->
           begin try (name, List.assoc name vars) with Not_found ->
             raise (Hammer_errors.HammerError
                      "internal translation error: case scrutinee is not in scope")
           end
        | _ ->
           raise (Hammer_errors.HammerError
                    "internal translation error: propositional case was not normalized")
      in
      let index_formals = case_index_formals indty params params_num in
      (* The indices and their mask are used as one piece of information --
         the mask says which of the indices are forded and which contribute an
         index premise -- so a telescope position [check_prop] cannot classify
         degrades the whole occurrence to the index-free path rather than
         escaping.  That path is the one an occurrence which does not expose
         the family already takes: nothing is forded, no index equality is
         stated, and both bounds below merely quantify over the constructor
         arguments the fording would have solved, which weakens each of them.
         Escaping instead would abort the translation in every prover process
         at once and lose the goal outright. *)
      let indexing =
        match Coq_erasure.occurrence_indices indname scrutinee_ty with
        | None -> None
        | Some indices ->
           begin
             try Some (indices, Coq_erasure.informative_index_mask ctx index_formals)
             with _ -> None
           end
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
      let rec branches_fol = function
        | cname :: rest ->
           one_branch cname >>= fun branch ->
           branches_fol rest >>= fun more ->
           return (branch :: more)
        | [] -> return []
      in
      begin
        if Coq_typing.check_prop ctx scrutinee_ty then
          prop_to_formula ctx scrutinee_ty
        else
          make_guard ctx scrutinee_ty (Var scrutinee)
      end >>= fun inhabitation ->
      convert ctx lhs >>= fun predicate ->
      branches_fol constrs >>= fun bounds ->
      let lowers = List.map fst bounds and uppers = List.map snd bounds in
      let lower_conjs = match lowers with [] -> Const("$True") | _ -> join_right mk_and lowers in
      let upper_disjs = match uppers with [] -> Const("$False") | _ -> join_right mk_or uppers in
      close_fol (mk_impl (mk_and inhabitation lower_conjs) predicate) >>= fun lower ->
      add_axiom (mk_axiom (axname ^ "$lower") lower) >>
      close_fol (mk_impl (mk_and inhabitation predicate) upper_disjs) >>= fun upper ->
      add_axiom (mk_axiom (axname ^ "$upper") upper)
    in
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
              with _ -> None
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
         begin try Some (List.nth types k) with _ -> None end
      | Let(value, (name, ty, body)) ->
         begin match infer_term_type ((name, ty) :: ctx) body with
         | Some body_ty -> Some (simpl (substvar name value body_ty))
         | None -> None
         end
      | _ -> None
    in
    let case_aux_value vars indname matched_term return_type raw_return_type params_num branches indty =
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
        Hashing.find_or_insert_keyed occurrence_key coqterm_hash ctx aux_case
          begin fun cctx ctm ->
            match ctm with
            | Lam(_, _, Case(indname2, _, _, _, _, _)) ->
               let name = "$_case_" ^ indname2 ^ "$" ^ unique_id () in
               record_lift_stats "case_aux" name cctx ctm;
               lambda_lifting [] name name (ctx_to_vars cctx) [] ctm
            | _ -> internal_error "case auxiliary lifting lost its normalized case body"
          end) >>= fun aux ->
      if scrutinee_is_prop then
        return (Some aux)
      else
        convert ctx matched_term >>= fun mt ->
        return (Some (App(aux, mt)))
    in
    (* The link equation for a case whose scrutinee is not a variable.
       [case_aux_value] declines when the scrutinee's type cannot be closed over
       [vars]; every other case omission is logged, so log that one too rather
       than let the equation disappear with nothing in the dump to point at. *)
    let emit_case_link ?premise axname vars lhs indname matched_term return_type
        raw_return_type params_num branches indty is_prop =
      case_aux_value vars indname matched_term return_type raw_return_type
        params_num branches indty
      >>= function
      | None ->
         log 2 ("case-axiom-omitted: unresolved-scrutinee-type " ^ axname ^
                " (" ^ indname ^ ")");
         return ()
      | Some rhs -> emit_equation ?premise (axname ^ "$link") vars lhs rhs is_prop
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
              let raw_params = get_params indty raw_return_type params_num in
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
              if Coq_erasure.returns_proposition (List.rev vars) return_type
              then
                if not opt_dependent_types || not (List.for_all Defhash.mem constrs) then begin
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
                if not opt_dependent_types || not (List.for_all Defhash.mem constrs) then begin
                  log 2 ("case-axiom-omitted: proof elimination unavailable " ^ axname);
                  return ()
                end
                else begin
                  match matched_term with
                  | Var _ ->
                  begin
                    match
                      Coq_erasure.classify ~siblings:index_siblings
                        (List.rev vars) indname params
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
                       raise (Hammer_errors.HammerError
                                ("internal translation error: informative elimination from a non-singleton proposition " ^
                                 indname ^ " with return predicate " ^
                                 string_of_coqterm return_type))
                  end
                  | _ ->
                     record_case_dependency ();
                     emit_case_link ?premise axname vars lhs indname matched_term
                       return_type raw_return_type params_num branches indty false
                end
              else begin
                record_case_dependency ();
                let collapse_subset_case subset_args carrier_idx =
                  collapse_subset_case ~matched_term ~vars ~constrs ~branches
                    subset_args carrier_idx
                in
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
                         match Coq_erasure.occurrence_indices indname scrutinee_ty with
                         | None -> None
                         | Some indices ->
                            (* The informative positions of the index telescope
                               are the same for every branch, so decide
                               propositional-ness once here rather than once per
                               constructor.  A position [check_prop] cannot
                               classify degrades the whole occurrence to the
                               index-free path -- nothing forded, nothing
                               pruned, every branch emitted, and for a
                               carrier-collapsing family no equation at all --
                               which is what an occurrence not exposing the
                               family already takes.  Escaping instead would
                               abort the translation in every prover process at
                               once and lose the goal outright. *)
                            let formals =
                              case_index_formals indty params params_num
                            in
                            match
                              try
                                Some (Coq_erasure.informative_index_mask
                                        (List.rev vars) formals)
                              with _ -> None
                            with
                            | None ->
                               log 2 ("case-index-unclassified: " ^ axname ^
                                      " (" ^ indname ^ ")");
                               None
                            | Some informative -> Some (indices, informative)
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
                       and axname2 = axname ^ "$" ^ short_name cname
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
                     List.fold_left
                       (fun acc (_, lhs2, vars2, axname2, body2) ->
                          acc >> compile_case ?premise lhs2 vars2 axname2 body2)
                       (return ()) prepared
                  | _ ->
                     emit_case_link ?premise axname vars lhs indname matched_term
                       return_type raw_return_type params_num branches indty
                       (Coq_typing.check_prop (List.rev vars) case_body)
                in
                if opt_dependent_types then
                  match
                    Coq_erasure.classify ~siblings:index_siblings
                      (List.rev vars) indname params
                  with
                  | Coq_erasure.CSubset {
                      carrier_idx; subset_args; index_formals = []; _
                    } ->
                     compile_case ?premise lhs vars axname
                       (collapse_subset_case subset_args carrier_idx)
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
         emit_leaf ?premise axname vars lhs fix_body
      | body2 ->
         emit_leaf ?premise axname vars lhs body2
    in
    match tm with
    | Cast(Const("$Proof"), _) | Const("$Proof") ->
       return (Const("$Proof"))
    | Case(indname, _, _, _, _, _) ->
       let fname =
         if name0 = "" then "$_case_" ^ indname ^ "$" ^ unique_id () else name0
       in
       let axname = if name0 = "" then fname else axname0 in
       convert (List.rev fvars) (mk_long_app (Const(fname)) (mk_vars fvars))
       >>= fun replacement ->
       compile_case (mk_long_app replacement (mk_vars lvars)) (fvars @ lvars) axname tm >>
       return replacement
    | _ ->
       raise (Hammer_errors.HammerError "internal translation error: expected case expression")

(*****************************************************************************************)
(* Convert definitions to axioms *)

(* Invariant: there is no variable covering in `tm'; the variables
   from ctx are pairwise distinct and they do not occur bound in `tm'.
   An [is_membership_candidate] is translated by [convert_unbridged] as any
   other term, and the axioms of its membership bridge, if it gets one, are
   added to that translation.  The operands of [>>] are evaluated right to
   left, so the type is converted before the bridge is built.  The order is
   immaterial: the bridge converts the type again, and the two conversions
   share their lifts through the cache whichever runs first, since a type
   whose bridge mints a lift that the cache does not share gets no bridge
   ([add_membership_bridge]). *)
and convert ctx tm =
  match tm with
  | App(_) | Const(_) when Coq_erasure.is_membership_candidate tm ->
     add_membership_bridge ctx tm >>
     convert_unbridged ctx tm
  | _ ->
     convert_unbridged ctx tm

and convert_unbridged ctx tm =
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
                       not (Coq_erasure.proof_like_after_erasure ctx arg) &&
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
          | Const cname, args ->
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
                           Coq_erasure.classify ~siblings:index_siblings
                             ctx indname params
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
  if Coq_erasure.proof_like_after_erasure ctx tm then
    return (Const("$Proof"))
  else if Coq_erasure.lifts_proposition ctx tm then
    let name = unshared_lift_name "$_prop_"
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

(* [Coq_erasure.walk_expansion] follows this function (see [guard_leaf]). *)
and prop_to_formula ctx tm =
  statement_prefix ctx tm >>= fun (links, body) ->
  return (assemble_prefix links body)

(* The leading prefix of the proposition [tm] in [ctx] and the formula of its
   body, of which [prop_to_formula] is the [assemble_prefix]: its outer
   products, a proposition being a premise and any other domain a guarded
   binder, whatever premises stand between two binders. *)
and statement_prefix ctx tm =
  debug 3 (fun () -> print_header "prop_to_formula" tm ctx);
  match tm with
  | Prod(vname, ty1, ty2) ->
     if Coq_typing.check_prop ctx ty1 then
       prop_to_formula ctx ty1 >>= fun tm1 ->
       statement_prefix ctx (subst_proof vname ty1 ty2) >>= fun (links, body) ->
       return (Prefix_premise tm1 :: links, body)
     else
       guarded_binder ctx vname ty1 >>= fun binder ->
       statement_prefix ((vname, ty1) :: ctx) ty2 >>= fun (links, body) ->
       return (Prefix_binder binder :: links, body)
  | _ ->
     convert_unbridged ctx tm >>= fun body ->
     return ([], body)

(* The [prefix_binder] of [vname] at [ty], bound in [ctx]. *)
and guarded_binder ctx vname ty =
  let ctx = (vname, ty) :: ctx in
  let unshared = !unshared_lifts in
  make_guard ctx ty (Var(vname)) >>= fun guard ->
  return { binder_name = vname; binder_context = ctx; binder_type = ty;
           binder_guard = guard; binder_unshared = !unshared_lifts <> unshared;
           binder_alternatives = lazy (enum_alternatives ctx ty) }

(* `x' does not get converted.  [Coq_erasure.walk_expansion] follows this
   function, [expand_guard_leaf], [make_guard] and [prop_to_formula] to bound
   the expansion of a guard: the guards an expansion holds, those of the
   axioms of the lifts it mints, and those it reaches through the variable of
   a let, whose symbol [Defhash] unfolds, are the edges of that walk, and the
   bounds make the instances on a cycle regular, so that their guards are
   atoms.  A guard at a type as written is expanded at most once on any path
   of the translation, by [expanding_guards].  With the bounds set, one
   re-entry remains, which is no edge: the expansion substitutes the guarded
   term for the carrier of the telescope, and a lift in a payload that closes
   over that term guards it at the type being expanded -- the match of
   [{b : bool | if b then A else B}], lifted over the variable [x] whose
   guard is expanded, while the walk reads the carrier at [bool]
   (membership_bridge_transl.v, [q_self]).  The stack cuts it: a guard at a
   type on the stack is the typing atom [$HasType(x, T)], which states the
   same membership as the expansion.  With the bounds unset nothing walks,
   and the instance keeps its class; after a failed walk the instance takes
   the verdict of its declaration and otherwise keeps its class
   ([Coq_erasure.expansion_verdict]), its expansion then being cut only where
   [expanding_guards] cuts, on the cycles on which the guard at a type meets
   the guard at the same type as written: [loopE] of
   [loopE : (exists _ : loopE, True) -> loopE], and [L] of
   [Inductive L := l0 | l1 : inhabited L -> L], whose bridge, asked for by
   its payload, is built while its guard is expanded and meets that guard
   again.  It does not cut a type that reaches itself through a let whose
   value is a type, in its own payload: [Lt] of
   [lt1 : (let T := Lt in exists _ : T, True) -> Lt] meets its guard again at
   the [$_let_] symbol that each conversion of the let mints anew, which no
   key on the stack matches, and its expansion does not end. *)
and guard_leaf ctx ty x =
  debug 3 (fun () -> print_header_nonl "guard_leaf" ty ctx; print_coqterm x; print_newline ());
  match expanded_occurrence ctx ty with
  | Some _ as occurrence ->
     let key = guard_key ctx ty in
     if List.mem key !expanding_guards then
       expand_guard_leaf ctx ty x None
     else begin
       expanding_guards := key :: !expanding_guards;
       Fun.protect
         ~finally:(fun () -> expanding_guards := List.tl !expanding_guards)
         (fun () -> expand_guard_leaf ctx ty x occurrence)
     end
  | None ->
     expand_guard_leaf ctx ty x None

(* The guard at [ty] of [x] for the [expanded_occurrence] [occurrence] of [ty],
   or the typing atom when that is [None].  The type of the atom is converted
   without the hook of [convert].  A type that is not expanded would get no
   bridge from it; for a type on [expanding_guards], the hook would build its
   bridge, whose expansion meets the type on the stack and converts it again,
   without end.  A type gets its bridge where it occurs as a term.
   [Coq_erasure.walk_expansion] follows this function (see [guard_leaf]). *)
and expand_guard_leaf ctx ty x occurrence =
  let fallback () =
    convert_unbridged ctx ty >>= fun ty1 ->
    return (mk_hastype x ty1)
  in
  let rec formulas ctx = function
    | [] -> return []
    | prop_ty :: prop_tys ->
       prop_to_formula ctx prop_ty >>= fun f ->
       formulas ctx prop_tys >>= fun fs ->
       return (f :: fs)
  in
  let conjoin = function
    | [] -> Const("$True")
    | fs -> join_right mk_and fs
  in
  let internal_error msg =
    raise
      (Hammer_errors.HammerError
         ("internal translation error: indexed guard " ^ msg))
  in
  let nth_index indices pos =
    try List.nth indices pos with Failure _ ->
      internal_error "refers to an index outside the occurrence telescope"
  in
  let subst_env env tm =
    List.fold_left
      (fun tm (name, value) ->
         if var_occurs name tm then substvar name value tm else tm)
      tm env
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
         let ty = subst_env env (instantiate formals indices ty) in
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
    simpl (subst_env env (instantiate formals indices tm))
  in
  let index_equations formals indices env eqs =
    List.map
      (fun (pos, pattern) ->
         mk_eq (nth_index indices pos)
           (prepare_term formals indices env pattern))
      eqs
  in
  (* The shape of the guard is decided before any formula is built.  Payload
     translation is kept outside, so a bug in it surfaces instead of quietly
     weakening the guard. *)
  match occurrence with
    | None ->
       fallback ()
    | Some (_, indices, Coq_erasure.CSubset {
        carrier_idx; carrier_name; subset_args; prop_args; solved; index_eqs;
        index_formals
      }) ->
       (* A refinement guard is expanded at the occurrence itself: the carrier
          guard is conjoined with the translated payload and residual result-
          index equations.  The same leaf is used in hypotheses and conclusions.
          The retained named telescope lets solved arguments, erased proofs and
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
       return (conjoin (carrier_guard :: payloads @ equations))
    | Some (params, indices, Coq_erasure.CEnum enum) ->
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
         return (mk_and (mk_eq x tag) (conjoin (payloads @ equations)))
       in
       let rec disjs = function
         | [] -> return []
         | ctor :: ctors ->
            one_ctor ctor >>= fun f ->
            disjs ctors >>= fun fs ->
            return (f :: fs)
       in
       (* A CEnum guard reuses the existing inversion scheme as a self-contained
          disjunction of constructor tags, payload formulas and instantiated
          result-index equations; non-guard occurrences still use the ordinary
          declaration-level inversion axiom. *)
       disjs enum.Coq_erasure.enum_constructors >>= fun fs ->
       return (match fs with [] -> Const("$False") | _ -> join_right mk_or fs)
    | Some (_, _, Coq_erasure.CEmpty) ->
       (* The guard for an empty classified type is false, matching the
          zero-constructor inversion scheme. *)
       return (Const("$False"))
    | Some (_, _, (Coq_erasure.CPropSingleton | Coq_erasure.CRegular)) ->
       internal_error "received a non-expandable classification"

(* `x' does not get converted.  [Coq_erasure.walk_expansion] follows this
   function (see [guard_leaf]). *)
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
  applied_prefix ctx ty x >>= fun (links, leaf) ->
  return (assemble_prefix links leaf)

(* The leading prefix of the type [ty] in [ctx] of [x], its argument binders
   and premises, and the guard of the leaf, of which [type_to_guard] is the
   [assemble_prefix]. *)
and applied_prefix ctx ty x =
  debug 3 (fun () -> print_header_nonl "type_to_guard" ty ctx; print_coqterm x; print_newline ());
  match ty with
  | Prod(vname, ty1, ty2) ->
     if Coq_typing.check_prop ctx ty1 then
       prop_to_formula ctx ty1 >>= fun tm1 ->
       (* Prop domains use pruned arity: proof arguments are formulas, not term
          arguments, so [x] is deliberately left unapplied across the implication,
          matching the erased program occurrence. *)
       applied_prefix ctx (subst_proof vname ty1 ty2) x >>= fun (links, leaf) ->
       return (Prefix_premise tm1 :: links, leaf)
     else
       guarded_binder ctx vname ty1 >>= fun binder ->
       applied_prefix ((vname, ty1) :: ctx) ty2 (App(x, (Var(vname))))
       >>= fun (links, leaf) ->
       return (Prefix_binder binder :: links, leaf)
  | _ ->
     guard_leaf ctx ty x >>= fun leaf ->
     return ([], leaf)

(* The formula of the leading prefix and body [prefix] of the statement or
   applied typing of the axiom [axiom], paired with the [prefix_product] when
   some guard of the prefix is its typing atom.  As antecedents, the expanded
   enumeration guards of the prefix multiply the clauses of the axiom by
   their numbers of alternatives.  When the product exceeds
   [opt_guard_clause_factor], with [opt_guard_expansion_bounds] and Hammer
   MembershipBridge, each of them is the typing atom ([membership_atom]),
   whose meaning the membership bridge of the type gives; the axiom is then
   one clause with one literal per such binder.  Every other guard of the
   prefix is the one [make_guard] made -- that of a subset or another type,
   and an enumeration guard whose type gets no bridge, which keeps its
   expansion -- and so is every guard within a premise or the body.  The
   product counts every enumeration guard of the prefix, so it is a function
   of the axiom as [prop_to_formula] or [type_to_guard] states it.  The
   conjecture is exempt: after negation the guards of its binders are
   asserted, and an asserted expansion is one clause.

   The prefix is translated as [prop_to_formula] and [type_to_guard] translate
   it, and the bridges are asked for after it, for the types that may get one
   ([membership_atom]): an axiom that takes no atom is their formula, made by
   the same calls in the same order, and consumes the same fresh identifiers,
   so that the numbering of a problem changes only from its first axiom that
   takes an atom.  The formula of an expansion that an atom replaces is
   dropped; the axioms its translation added stay with the axiom, and the
   bridge, which expands the same type, adds them as well.  An expansion that
   mints a lift the cache does not share is never dropped: the bridge of its
   type would mint one too and be rejected ([add_membership_bridge]), so its
   bridge is not asked for. *)
and prefix_formula axiom prefix =
  prefix >>= fun (links, body) ->
  let product =
    if opt_guard_expansion_bounds && !opt_membership_bridge &&
       axiom <> conjecture_name
    then prefix_product links
    else 1
  in
  if product <= opt_guard_clause_factor then
    return (assemble_prefix links body, None)
  else
    let rec atomize = function
      | [] -> return ([], false)
      | Prefix_binder ({ binder_alternatives = lazy (Some _); _ } as binder)
        :: links ->
         membership_atom binder >>= fun atom ->
         atomize links >>= fun (links, atoms) ->
         begin match atom with
         | Some atom ->
            return
              (Prefix_binder { binder with binder_guard = atom } :: links, true)
         | None ->
            return (Prefix_binder binder :: links, atoms)
         end
      | link :: links ->
         atomize links >>= fun (links, atoms) ->
         return (link :: links, atoms)
    in
    atomize links >>= fun (links, atoms) ->
    return (assemble_prefix links body, if atoms then Some product else None)

(* The typing atom [$HasType(x, T)] for the guard of the binder [x] of a
   prefix at the enumeration [T], with the membership bridge of [T] among the
   axioms, or [None] when [T] gets no bridge: a type definition, which is no
   [is_membership_candidate], a type whose context slice binds a type, a type
   whose expansion minted a lift that the cache does not share, a candidate
   that [add_membership_bridge] rejects otherwise, or a type in
   [reentrant_memberships], whose bridge may be a tautology.  A guard is
   stated by its atom only together with the bridge that gives the atom its
   meaning.  The bridge is asked for only when the type may get one as far as
   the guard already made tells, so that an axiom whose prefix takes no atom
   asks for no bridge that the rule alone would build. *)
and membership_atom binder =
  let ctx = binder.binder_context and ty = binder.binder_type in
  if not (Coq_erasure.is_membership_candidate ty) || binder.binder_unshared ||
     Coq_erasure.slice_binds_type ctx ty
  then
    return None
  else
    let reentrant () =
      Hashtbl.mem reentrant_memberships (guard_key ctx ty)
    in
    if reentrant () then
      return None
    else
      add_membership_bridge ctx ty >>= fun marker ->
      let bridged =
        match marker with
        | Const(c) -> Hhlib.string_begins_with c "$_member_"
        | _ -> false
      in
      if bridged && not (reentrant ()) then
        convert_unbridged ctx ty >>= fun ty1 ->
        return (Some (mk_hastype (Var(binder.binder_name)) ty1))
      else
        return None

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
   order of [vars], with the context that binds them all. *)
and binder_guards ctx vars =
  match vars with
  | (name, ty) :: vars2 ->
     let ctx = (name, ty) :: ctx in
     make_guard ctx ty (Var(name)) >>= fun guard ->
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

(* A lifted symbol is defined at the number of context arguments which survive
   translation.  Validate an application by translating it first and reading
   the actual retained spine; syntactic proof tests are only approximations of
   the conversion path and must never authorize an equation or schema reuse. *)
and retained_context_arity ctx =
  List.length
    (List.filter
       (fun (name, _) ->
          not (try Coq_typing.check_proof_var ctx name with _ -> false))
       (ctx_to_vars ctx))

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
        let name = "$_lam_" ^ unique_id ()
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
    Hashing.find_or_insert_keyed (case_occurrence_key ctx tm) coqterm_hash ctx tm
      begin fun cctx ctm ->
        (* [case_lifting] mints its symbols internally, so the diagnostic
           identifies the entry by a fresh name of its own; it uses the name
           only to tell registry entries apart. *)
        record_lift_stats "case" ("$_case_" ^ unique_id ()) cctx ctm;
        case_lifting [] "" "" (ctx_to_vars cctx) [] ctm
      end)

and remove_cast ctx tm =
  debug 3 (fun () -> print_header "remove_cast" tm ctx);
  match tm with
  | Cast(trm, ty) ->
      let fname = unshared_lift_name "$_cast_"
      in
      let (def, occurrence) = Coq_erasure.lift_definition ctx fname trm ty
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
        record_lift_stats "fix" ("$_fix_" ^ unique_id ()) cctx ctm;
        fix_lifting [] "" "" (ctx_to_vars cctx) [] ctm
      end)

and remove_let ctx tm =
  debug 3 (fun () -> print_header "remove_let" tm ctx);
  match tm with
  | Let(value, (name, ty, body)) ->
      let name2 = unshared_lift_name ("$_let_" ^ name ^ "_")
      in
      let (def, val2) = Coq_erasure.lift_definition ctx name2 value ty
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
  let eligible = Coq_erasure.is_arrow ctx ty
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
           add_type_unfolding_axiom ("$_arrow_" ^ unique_id ())
             (ctx_to_vars cctx) cty (return subject) >>
           return subject
        | _ ->
           let name = "$_type_" ^ unique_id ()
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
        add_axiom (mk_axiom ("$_link_" ^ unique_id ()) r)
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
         type definition or the type of a membership bridge, and then
         [type_to_guard] falls through to [guard_leaf]: the guard is not an
         extensional unfolding but another membership statement -- plain typing
         at the body, or the subset/enum/empty description of the very same
         type.  [tp] and [ty] are convertible (by delta, or [tp] is the
         translation of [ty]), so the two memberships are equivalent and there
         is no domain to be empty.  951862d weakened this case only as collateral
         damage. *)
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

(* The membership bridge [forall fv x. $HasType(x, T) <=> G(x, T)] of a type
   [ty] that [Coq_erasure.has_membership_bridge] accepts at the
   [expanded_occurrence] of [ty], or nothing for another
   [is_membership_candidate]: [G] is the expansion of [guard_leaf] at [ty], and
   [fv] are the free variables of the occurrence.  It is the unfolding axiom
   of a type that is not a product, an equivalence.  [T] is converted without
   the hook of [convert], which would ask for this bridge again.

   One type instance has one bridge, shared through the hash-consing of
   lifted types, and the cached axioms travel with every declaration that
   mentions the instance.  The key is the type in the slice of the context it
   depends on: [Hashing.canonical_key] would keep a variable that occurs only
   in the type of an unrelated binder, and a closed type would then get a
   second bridge, quantified over that variable.  The verdict depends on the
   key alone, so it is cached as well, and each type in each slice is
   classified once: a type that gets no bridge is cached with no axioms.  The
   cached term is a marker which the caller discards: the bridge's own symbol,
   or the type itself when it gets none.  The [$_] head of the symbol is what
   makes [with_lift_dependencies] record the structural dependencies collected
   while the bridge was built under that symbol, so that a cache hit delivers
   them as the miss did.

   A type whose bridge mints an [unshared_lifts] symbol gets no bridge
   either: the bridge would hold a symbol that the occurrence's own
   translation, minted apart, does not, and that no other formula mentions,
   so it would relate nothing -- [{P x} + {~ P x}], whose propositions are
   lifted per conversion, a type holding a [let], or a subset type whose
   predicate holds a proposition in term position, which the expansion [G]
   lifts.  The verdict reads the count of such symbols around the building of
   the whole bridge, the conversion of [T] and its expansion [G], so it
   follows whatever either lifts; the count is restored on return, so that a
   bridge built within the bridge of an enclosing type does not count for it.
   The bridge is built as a speculation ([speculate_translation]): no axiom
   of a dropped bridge is emitted. *)
and add_membership_bridge ctx ty =
  if !expanding_guards <> [] then begin
    let key = guard_key ctx ty in
    if List.mem key !expanding_guards then
      Hashing.bind_tentatively reentrant_memberships key ()
  end;
  let unshared = !unshared_lifts in
  Fun.protect ~finally:(fun () -> unshared_lifts := unshared) (fun () ->
    with_lift_dependencies (fun () ->
      Hashing.find_or_insert_keyed "member" coqterm_hash
        (Coq_erasure.context_slice ctx [ty]) ty
        begin fun cctx cty ->
          if Coq_erasure.has_membership_bridge expanded_occurrence cctx cty
          then
            let name = "$_member_" ^ unique_id ()
            and vars = ctx_to_vars cctx
            in
            let before = !unshared_lifts in
            let (bridge, speculation) =
              speculate_translation (fun () ->
                add_type_unfolding_axiom name vars cty
                  (convert_unbridged (vars_to_ctx vars) cty))
            in
            if !unshared_lifts = before then begin
              commit_speculation speculation;
              bridge >>
              return (Const(name))
            end else begin
              discard_speculation speculation;
              return cty
            end
          else
            return cty
        end))

and add_typing_axiom name ty =
  debug 2 (fun () -> print_endline ("add_typing_axiom: " ^ name));
  if not (is_logop name) && name <> "$True" && name <> "$False" && ty <> type_any then
    begin
      let axname = "$_typeof_" ^ name in
      let applied_form axiom =
        prefix_formula axiom (applied_prefix [] (refresh_bvars ty) (Const(name)))
      in
      (* The typing axioms of [name] at [ty]; [erasable] says that [ty] has
         erasable content.  A product under type lifting has two parts: the
         membership [make_guard] of [name] in its lifted type, and the applied
         form [type_to_guard] of [ty] at [name], which says how [name] behaves
         when applied: every argument guarded, every proof argument a premise,
         the saturated application in the result type.  A premise quantifying
         over a function is guarded by the membership, so without it the
         premise cannot be instantiated at [name] at all; the applied form
         spares the ATP the step through the unfolding axiom of the lifted
         type at every application.  Both are true by construction, [name]
         being declared at [ty].
         A product with erasable content has both parts whatever its target, a
         proposition included ([prop_case_only : prop_case_box -> Prop], whose
         applied form expands the enumeration of its argument).  A product
         without erasable content has the applied form only with Hammer
         AppliedTyping set and a target that is not a proposition: the guard
         [$HasType(c args, Prop)] it would conclude discharges nothing.  With
         the switch set the two parts are the axioms [$_typeof_<name>] and
         [$_typeof_<name>$applied], each a formula an ATP can use alone;
         unset, a product with erasable content has their conjunction under
         the first name, and any other product its membership alone.  An
         applied form that concludes nothing but its own antecedents
         ([concludes_its_antecedents]) is a tautology and is not emitted: the
         application of the constructor of a subset type is erased to its
         carrier, and its applied form concludes the guard of the carrier and
         the predicate, both premises of its own.  So a product with
         erasable content has the axiom [$_typeof_<name>$applied] with the
         switch set exactly when, unset, its applied form is a conjunct of
         [$_typeof_<name>] that is not such a tautology.  Every other type
         has one formula: its applied form if it has erasable content, which
         expands the payload (for a leaf type the two guards coincide, and
         under subset erasure [name] denotes its carrier), and its membership
         otherwise.  The guards of the argument binders of an applied form
         are those of [prefix_formula]. *)
      let add_typing_axioms erasable =
        match ty with
        | Prod(_) when opt_type_lifting &&
                       (erasable ||
                        (!opt_applied_typing &&
                         not (Coq_typing.check_type_target_is_prop ty))) ->
           let applied_name =
             if !opt_applied_typing then axname ^ "$applied" else axname
           in
           applied_form applied_name >>= fun (applied, atoms) ->
           make_guard [] (refresh_bvars ty) (Const(name)) >>= fun memb ->
           if !opt_applied_typing then
             add_axiom (mk_axiom axname memb) >>
             if concludes_its_antecedents applied then
               return ()
             else begin
               log_prefix_atoms applied_name atoms;
               add_axiom (mk_axiom applied_name applied)
             end
           else begin
             log_prefix_atoms applied_name atoms;
             add_axiom (mk_axiom axname (mk_and memb applied))
           end
        | _ ->
           begin
             if erasable then applied_form axname
             else
               make_guard [] ty (Const(name)) >>= fun guard ->
               return (guard, None)
           end >>= fun (guard, atoms) ->
           log_prefix_atoms axname atoms;
           add_axiom (mk_axiom axname guard)
      in
      if opt_dependent_types &&
         Coq_erasure.has_erasable_content ~siblings:index_siblings [] ty
      then
        (* When the type contains erasure-relevant refinements/enums, the
           applied form is built directly through type_to_guard.  This
           bypasses type lifting/optimization so payloads are expanded per
           occurrence.  Every function into an enum or a refinement lands
           here, [elt -> bool] being the common case. *)
        add_typing_axioms true
      else if opt_omit_prop_typing_axioms && Coq_typing.check_type_target_is_prop ty then
        return ()
      else if opt_type_optimization &&
          (Coq_typing.check_type_target_is_type ty || Coq_typing.check_type_target_is_prop ty) then
        begin
          let fix_ax ax =
            let xvar = refresh_varname "X"
            in
            let rec hlp tm =
              match tm with
              | Quant("!", (vname, _, body)) ->
                Quant("!", (vname, type_any, hlp body))
              | App(App(Const("=>"), x), y) ->
                App(App(Const("=>"), x), hlp y)
              | Equal(x, y) ->
                if opt_hastype then
                  mk_equiv
                    (App(App(Const "$HasType", x), Var(xvar)))
                    (App(App(Const "$HasType", y), Var(xvar)))
                else
                  mk_equiv (App(x, Var(xvar))) (App(y, Var(xvar)))
              | _ -> failwith "add_typing_axiom: fix_ax"
            in
            mk_forall xvar type_any (hlp ax)
          in
          let name2 = "$_type_" ^ name ^ "_" ^ unique_id ()
          and args = Coq_typing.get_type_args ty
          in
          (* TODO: fix proof arguments in ax *)
          let ys = mk_vars args
          in
          let ax =
            mk_long_forall args
              (mk_eq
                 (mk_long_app (Const(name2)) ys)
                 (mk_long_app (Const(name)) ys))
          in
          make_guard [] ty (Const(name2)) >>= fun guard ->
          add_axiom (mk_axiom ("$_tydef_" ^ name2) (fix_ax ax)) >>
          add_axiom (mk_axiom ("$_typeof_" ^ name) guard)
        end
      else
        add_typing_axioms false
    end
  else
    return ()

and add_def_eq_axiom (name, value, ty, srt) =
  debug 2 (fun () -> print_endline ("add_def_eq_axiom: " ^ name));
  let axname = "$_def_" ^ name
  in
  match Coq_erasure.definition_statement name value ty with
  | Coq_erasure.Def_lambda ->
     lambda_lifting [] axname name [] [] value >>
     return ()
  | Coq_erasure.Def_fixpoint ->
     fix_lifting [] axname name [] [] value >>
     return ()
  | Coq_erasure.Def_case ->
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
  | Coq_erasure.Def_none ->
     return ()
  | Coq_erasure.Def_type_unfolding ->
     add_def_eq_type_axiom axname name [] value
  | Coq_erasure.Def_equivalence term_equation ->
     prop_to_formula [] value >>= fun r ->
     add_axiom (mk_axiom axname (mk_equiv (Const(name)) r)) >>
     (* the definition also occurs in term position; see
        `opt_prop_def_term_eqs' *)
     if term_equation then
       convert [] value >>= fun r2 ->
       add_axiom (mk_axiom (axname ^ "$term") (mk_eq (Const(name)) r2))
     else
       return ()
  | Coq_erasure.Def_equation ->
     convert [] value >>= fun r ->
     add_axiom (mk_axiom axname (mk_eq (Const(name)) r))

(* A declaration that erases to its carrier at every occurrence has no
   constructor symbol left for the declaration-level structural axioms to
   describe: injectivity of the erased constructor degenerates to a tautology,
   and inversion asserts a constructor shape the occurrence-level expansion
   never produces.  Only declaration-independent classifications qualify --
   [classify_decl] returns [None] for parameter-dependent declarations, whose
   structural axioms are therefore kept. *)
and skip_refinement_decl_axioms indname =
  opt_dependent_types &&
  match Coq_erasure.classify_decl ~siblings:index_siblings indname with
  | Some (Coq_erasure.CSubset _) -> true
  | _ -> false

and add_injection_axioms params_num constr =
  debug 2 (fun () -> print_endline ("add_injection_axioms: " ^ constr));
  let ty = coqdef_type (Defhash.find constr)
  in
  (* Status quo structural axiom: constructor injectivity is pre-existing.  For
     proof fields, proof irrelevance permits replacing the old generated
     $Proof = $Proof conjuncts by a neutral tautology; the consistency canaries
     are intentionally ATP-level tests, and preserving this harmless clutter
     keeps their search profile stable while removing the misleading proof
     equality from generated axioms. *)
  let proof_irrel_marker =
    mk_eq (Const("Hammer.ProofIrrel")) (Const("Hammer.ProofIrrel"))
  in
  let add_arg_eq is_param ctx ty name1 name2 conjs =
    if is_param then
      (* Constructor parameters are fixed by a homogeneous CIC equality; they
         are not injective payloads.  More importantly, a parameter-dependent
         declaration may collapse some constructor instances to their carrier,
         so inferring parameter equality from the erased FOL premise would be
         unsound. *)
      conjs
    else if Coq_typing.check_prop ctx ty then
      proof_irrel_marker :: conjs
    else
      (mk_eq (Var(name1)) (Var(name2))) :: conjs
  in
  let conjoin = function
    | [] -> Const("$True")
    | conjs -> join_left mk_and conjs
  in
  let rec hlp arg_index ctx ty1 ty2 args1 args2 conjs =
    match ty1, ty2 with
    | Prod(name1, lty1, value1), Prod(name2, lty2, value2) ->
      let lname1 = refresh_varname name1
      and lname2 = refresh_varname name2
      in
      let lvalue1 = simple_subst name1 (Var(lname1)) value1
      and lvalue2 = simple_subst name2 (Var(lname2)) value2
      in
      let conjs2 =
        add_arg_eq (arg_index < params_num) ctx lty1 lname1 lname2 conjs
      in
      mk_forall lname1 lty1
        (mk_forall lname2 lty2
           (hlp (arg_index + 1) ((lname1, lty1) :: (lname2, lty2) :: ctx)
              lvalue1 lvalue2 (Var(lname1) :: args1) (Var(lname2) :: args2) conjs2))
    | _ ->
      mk_impl
        (mk_eq (mk_long_app (Const(constr)) (List.rev args1))
           (mk_long_app (Const(constr)) (List.rev args2)))
        (conjoin conjs)
  in
  let rec hlp2 arg_index ctx ty1 ty2 args1 args2 conjs =
    match ty1, ty2 with
    | Prod(name1, lty1, value1), Prod(name2, lty2, value2) ->
      let lname1 = refresh_varname name1
      and lname2 = refresh_varname name2
      in
      let lvalue1 = simple_subst name1 (Var(lname1)) value1
      and lvalue2 = simple_subst name2 (Var(lname2)) value2
      in
      let conjs2 =
        add_arg_eq (arg_index < params_num) ctx lty1 lname1 lname2 conjs
      in
      (hlp2 (arg_index + 1) ((lname1, lty1) :: (lname2, lty2) :: ctx)
         lvalue1 lvalue2 (Var(lname1) :: args1) (Var(lname2) :: args2) conjs2)
      >>= fun r ->
      return (mk_forall lname1 type_any (mk_forall lname2 type_any r))
    | _ ->
      prop_to_formula ctx
        (mk_impl
           (mk_eq (mk_long_app (Const(constr)) (List.rev args1))
              (mk_long_app (Const(constr)) (List.rev args2)))
           (conjoin conjs))
  in
  match ty with
  | Prod(_) ->
     begin
       if !opt_closure_guards || opt_injectivity_guards then
         prop_to_formula [] (hlp 0 [] ty ty [] [] [])
       else
         hlp2 0 [] ty ty [] [] []
     end >>= fun ax ->
     add_axiom (mk_axiom ("$_inj_" ^ constr) ax)
  | _ ->
     return ()

and add_constructor_discrimination indname num_constructors available =
  let count = List.length available in
  if count < 2 then
    return ()
  else
    let constructors =
      List.map
        (fun (ordinal, name) ->
           let vars = Coq_typing.get_type_args (coqdef_type (Defhash.find name)) in
           (ordinal, name, vars, mk_long_app (Const name) (mk_vars vars)))
        available
    in
    let quantify convert_body vars body =
      if !opt_closure_guards || opt_discrimination_guards then
        let rec guarded ctx = function
          | Quant("!", binder) -> convert_quant ctx "!" binder guarded
          | tm -> convert_body ctx tm
        in
        guarded [] (mk_long_forall vars body)
      else
        make_fol_forall ~convert_body [] vars body
    in
    (* Each pair needs one literal. Alternatively, one unary predicate per
       bit of the kernel ordinal separates the constructor images. A model
       of the pairwise disequalities can interpret each bit as the union of
       the guarded images whose ordinal has that bit set. *)
    let rec bit_width n = if n = 0 then 0 else 1 + bit_width (n lsr 1) in
    let width = bit_width (num_constructors - 1) in
    if count <= 2 * width + 1 then
      List.fold_left
        (fun acc ((_, c1, vars1, term1), (_, c2, vars2, term2)) ->
           acc >>
           (quantify prop_to_formula (vars1 @ vars2) (mk_not (mk_eq term1 term2))
            >>= fun ax ->
            add_axiom (mk_axiom ("$_discrim_" ^ c1 ^ "$" ^ c2) ax)))
        (return ()) (Hhlib.mk_pairs constructors)
    else
      let bits =
        List.init width
          (fun bit -> Const ("$_ctor_bit_" ^ indname ^ "$" ^ string_of_int bit))
      in
      List.fold_left
        (fun acc (ordinal, name, vars, term) ->
           let code ctx term =
             convert_term ctx term >>= fun term ->
             let literals =
               List.mapi
                 (fun bit pred ->
                    let atom = App(pred, term) in
                    if ordinal land (1 lsl bit) = 0 then mk_not atom else atom)
                 bits
             in
             return (join_left mk_and literals)
           in
           acc >>
           (quantify code vars term >>= fun ax ->
            add_axiom (mk_axiom ("$_ctor_code_" ^ indname ^ "$" ^ name) ax)))
        (return ()) constructors

(******************************************************************************)
(* The template of a family's inverse *)

(* How the arguments [retained] of the translation of an application line
   up with its arguments, given by whether each is informative ([mask]).
   The translation of an application drops an argument that it converts to
   [$Proof] and keeps any other ([convert_unbridged]): a proof that is a
   variable is dropped, and one that is a constant or a lemma application is
   kept.  Which proof is kept is read off the count of [retained] alone, so
   the arguments are attributed only where the count leaves no choice:
   [Dropped aligned] when [retained] has one argument for each informative
   one, every proof dropped, and [Kept aligned] when it has one for each
   argument and some argument is a proof, every proof kept, where [aligned]
   has [None] for a proof and the translation of any other argument.  The
   count is [Unattributed] when it lies strictly between, some proof kept
   and some dropped, and [Misaligned] when it lies outside, an informative
   argument dropped. *)
type alignment =
  | Dropped of coqterm option list
  | Kept of coqterm option list
  | Unattributed
  | Misaligned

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
  else if informative < retained_num && retained_num < args_num then
    Unattributed
  else
    Misaligned

(* The pattern of the term [t] of [ctx], whose translation is [tr], with the
   variables [vars] as pattern variables: [pat_of] on a term already
   translated.  The typed term decides the reading and the translation gives
   its pieces, aligned argument by argument.  A constructor application is a
   [PCtor] only when the mask of its fields is determined at every instance
   of the variables [varying] ([Coq_erasure.constructor_argument_mask]) and
   its translation drops every proof argument ([align_arguments]); any other
   is stuck. *)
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
       Coq_erasure.constructor_argument_mask ~siblings:index_siblings ~varying
         ctx d args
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
        | Kept _ | Unattributed | Misaligned -> None
        end
     | None -> None
     end
  | _ -> None

(* [read_pat], with the invariant of the patterns checked: the term of the
   pattern is the translation it is read from. *)
let checked_pat ctx ~varying vars t tr =
  let p = read_pat ctx ~varying vars t tr in
  if Spec_rules.term_of_pat p <> tr then
    internal_error
      ("the pattern of " ^ string_of_coqterm t ^ " is not its translation "
       ^ string_of_coqterm tr);
  p

let pat_of ctx ~varying ~vars t =
  convert_term ctx t >>= fun tr ->
  return (checked_pat ctx ~varying vars t tr)

(* The first family of the mutual block of [indname], in the order of the
   block, that the type [ty] names outside the types of its proofs, the
   casts that replace its proof variables ([subst_proof]), which the
   translation erases; nothing is unfolded. *)
let named_family indname ty =
  let erased =
    map_coqterm
      (fun _ t ->
         match t with Cast (Const "$Proof", _) -> Const "$Proof" | _ -> t)
      ty
  in
  List.find_opt (fun f -> term_mentions_const [f] erased)
    (Coq_erasure.mutual_block indname)

(* The recursive entries of a field [subject], or of a payload when it is
   [None], of the declared type [ty] in [ctx], translated to [translated],
   its guard or its proposition, in a branch of the inverse of [indname] at
   the parameters [params] whose earlier informative fields are [vars]
   ([Spec_rules.recursive_entry]): one entry where [ty] names a family of
   [indname]'s mutual block ([named_family]) or [translated] is the typing
   atom [$HasType(subject, F ...)], or for a payload the atom [F ...], of a
   family [F] of the block, and none otherwise.  The entry is known where
   [translated] is that atom and [ty] an application of [F]: the arguments
   of the atom are aligned with those of [ty] by whether each is
   informative ([Coq_erasure.family_argument_mask], [align_arguments]), so
   no index is translated again, and where they are attributed the index
   patterns are read off them by [checked_pat] at the index positions whose
   argument is informative, with [vars] as the pattern variables and as
   [varying] ([read_pat]), and the parameter arguments of [ty] are compared
   with [params] up to the names of their bound variables
   ([same_up_to_binders]).  Any other entry is one that nothing is known
   of: the family is nested in another type ([list (tree A n)]), under a
   binder ([nat -> fan A n]), in a type the translation lifts or a guard
   it expands, behind a definition applied to it, or [ty] is a term that
   the translation turned into the atom, such as a [let]; or some proof is
   kept and some dropped, or it is not decided which arguments are
   informative.  An application of [F] whose atom has an informative
   argument dropped, or more arguments than it, is an internal error: the
   reading and the translation disagree. *)
(* Whether the terms [ts] and [us] of [ctx] are, position by position, the
   same up to the names of their bound variables: equal in the canonical
   form of [Hashing.canonical] over the slice of [ctx] they read, which
   renames the variables of the slice and the bound variables alike.  The
   telescope of a constructor is read with its binders refreshed
   ([constructor_formals]), so an abstraction among the parameters that a
   field's type repeats is written there with other bound names than in
   [params].  Terms equal as written are the same with no canonical form
   built, whose substitutions draw fresh names. *)
let same_up_to_binders ctx ts us =
  List.equal (=) ts us ||
  let slice = Coq_erasure.context_slice ctx (ts @ us) in
  let canonical t =
    let (_, t, _) = Hashing.canonical slice t in
    t
  in
  List.equal (fun t u -> canonical t = canonical u) ts us

let recursive_entries indname ctx vars params subject ty translated =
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
       when Coq_erasure.same_mutual_block indname family ->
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
                         Option.map
                           (checked_pat ctx ~varying:vars vars index) tr)
                      (Hhlib.drop params_num (List.combine args aligned))))
           | Unattributed -> unknown
           | Misaligned ->
              internal_error
                ("the atom " ^ string_of_coqterm translated
                 ^ " does not line up with the informative arguments of "
                 ^ string_of_coqterm ty)
           end
        end
     | _ -> unknown
     end
  | _ ->
     match named_family indname ty with
     | Some family -> entry family false None
     | None -> []

(* The fields that an informative field is recorded with in [br_computed]
   ([Spec_rules.branch]), given its type [ty], its translated guard [guard]
   and the informative fields [vars] before it, last first.  Where [ty], as
   the telescope states it, is a function applied to arguments, they are the
   fields that those arguments mention and that the type argument [T] of
   some typing atom [$HasType(t, T)] of [guard], anywhere in it, mentions,
   in telescope order; otherwise none, and a field with none is not
   recorded.  A function is an abstraction, a fixpoint or a constant
   defined by a value other than an inductive type.  A guard that the
   translation computed away, such as the expansion of an enumeration,
   holds no typing atom at a type that mentions a field, so its field is
   not recorded.  The head constant of [ty] is looked up only for a field
   that [Coq_typing.check_prop] has found informative, and [check_prop],
   which reads the type of the head constant of an application, has looked
   it up first ([Defhash.find]), converting its declaration; so the lookup
   here draws no fresh identifier. *)
let computed_type_fields vars ty guard =
  let is_function head =
    match head with
    | Lam _ | Fix _ -> true
    | Const c when Defhash.mem c ->
       begin match coqdef_value (Defhash.find c) with
       | IndType _ -> false
       | Const c' -> c' <> c
       | _ -> true
       end
    | _ -> false
  in
  match flatten_app ty with
  | (head, (_ :: _ as args)) when is_function head ->
     let typed =
       fold_coqterm
         (fun ctx acc t ->
            match t with
            | App (App (Const "$HasType", _), typ) ->
               List.filter
                 (fun y -> not (List.mem_assoc y ctx) && var_occurs y typ)
                 vars
               @ acc
            | _ -> acc)
         [] guard
     in
     List.filter
       (fun y -> List.mem y typed && List.exists (var_occurs y) args)
       (List.rev vars)
  | _ -> []

(* The branch of the constructor [cname] in the template of [indname] in
   [ctx], from the instantiated [fields] and index [patterns] of its reading;
   [params] are the parameters and [index_mask] the informative index
   positions.  Each field is classified, guarded and substituted away as
   [convert_quant] does for an existential; then the index patterns are
   translated, the last position first, and the spine, in the order of the
   equations of the inverse ([Spec_rules.alternative] at [root_match]).  An
   index pattern is read with the informative fields as its variables and
   as [varying] ([read_pat]); the parameters are the declaration's. *)
let template_branch indname ctx ~data ~index_mask params
      (cname, (patterns, fields)) =
  if List.compare_lengths patterns index_mask <> 0 then
    internal_error
      (string_of_int (List.length patterns) ^ " indices of " ^ cname ^ " for "
       ^ string_of_int (List.length index_mask) ^ " index positions");
  let spine =
    if data then Some (mk_long_app (Const cname) (params @ mk_vars fields))
    else None
  in
  let rec walk ctx fields patterns spine items vars recursive computed =
    match fields with
    | (name, ty) :: fields' ->
       if Coq_typing.check_prop ctx ty then
         prop_to_formula ctx ty >>= fun prop ->
         let entries =
           recursive_entries indname ctx vars params None ty prop
         in
         let sub = subst_proof name ty in
         walk ctx (List.map (fun (x, t) -> (x, sub t)) fields')
           (List.map sub patterns) (Option.map sub spine)
           (Spec_rules.Payload prop :: items) vars
           (List.rev entries @ recursive) computed
       else
         let ctx = (name, ty) :: ctx in
         make_guard ctx ty (Var name) >>= fun guard ->
         let entries =
           recursive_entries indname ctx vars params (Some name) ty guard
         in
         let computed =
           match computed_type_fields vars ty guard with
           | [] -> computed
           | ys -> (name, ys) :: computed
         in
         walk ctx fields' patterns spine
           (Spec_rules.Field (name, guard) :: items) (name :: vars)
           (List.rev entries @ recursive) computed
    | [] ->
       let selected =
         List.filter_map
           (fun (p, informative) -> if informative then Some p else None)
           (List.combine patterns index_mask)
       in
       mapM (pat_of ctx ~varying:vars ~vars) (List.rev selected)
       >>= fun indices ->
       begin match spine with
       | Some tm -> convert_term ctx tm >>= fun tm -> return (Some tm)
       | None -> return None
       end >>= fun spine ->
       return
         { Spec_rules.br_ctor = cname; br_telescope = List.rev items;
           br_indices = List.rev indices; br_spine = spine;
           br_recursive = List.rev recursive;
           br_computed = List.rev computed }
  in
  walk ctx fields patterns spine [] [] [] []

(* How the template of the inverse of a family is built, in two stages: the
   first decides whether the family is a data family, whether it has no
   constructor and whether it has no parameter and no index, and the second
   builds the template from the variables drawn in the first
   ([template_stages]).  [ts_build ~branches:false] is the outer part alone,
   with no constructor read and no branch; [ts_build ~branches:true] has the
   branches of every constructor.  The second stage is run once, since it
   reuses the binder names drawn by the first. *)
type template_stages = {
  ts_data : bool;
  ts_empty : bool;
  ts_nullary : bool;
  ts_build : branches:bool -> Spec_rules.template axioms_monad;
}

(* The stages of the template of the inverse of [indname] in [ctx] at the
   instance that [instance params_num args] gives from the refreshed arity
   telescope [args]: the formal parameters, the parameters and the index
   formals.  [None] where no inverse is emitted: a constructor of [indname]
   is missing from the declarations, or [indname] is a data family that is a
   subset at the declaration ([add_def_axioms]).  Otherwise the first stage
   draws the arity telescope and the subject's name [X<id>], and [ts_build]
   reads the constructors, every one or none, and translates.

   The outer part is what the generic inverse states of its variables, the
   formals and the subject, under the current setting of Hammer
   ClosureGuards ([inverse_antecedent]).  The subject's type mentions every
   formal.  Without ClosureGuards a variable that is a proof is a premise
   and is substituted by proof casts, and an informative one has the guard
   that [inversion_keeps_guard] keeps, or none; with it every variable is
   bound with its guard ([binder_guards]), and nothing is substituted.  The
   proof casts are made in two rounds, each over the variables in order:
   the readings of the constructors take the first round and then the
   second, which casts the earlier proof variables in the types of the
   casts of the first, and the types of the outer part take the second.

   The fresh identifiers are drawn in this order: the arity telescope with
   the subject's name, the reading of every constructor, the proof casts of
   the two rounds, and only then the translations: the premises and the
   guards of the outer part in the order of the variables, the subject's
   last, and then the branches in constructor order, each in the context of
   all the variables ([template_branch]). *)
let template_stages ctx indname instance =
  match Coq_erasure.get_inductive indname with
  | None -> internal_error ("no inductive declaration of " ^ indname)
  | Some (constrs, params_num, indtype, _) ->
     let data = not (prop_family indtype) in
     if not (List.for_all Defhash.mem constrs) ||
          (data &&
             with_unique_ids_returned (fun () ->
               skip_refinement_decl_axioms indname))
     then
       None
     else
       let args = Coq_typing.get_type_args indtype
       and vname = "X" ^ unique_id ()
       in
       let (param_formals, params, formals) = instance params_num args in
       let vty = mk_long_app (Const indname) (params @ mk_vars formals) in
       let vars = param_formals @ formals @ [(vname, vty)] in
       let outer = List.rev vars @ ctx in
       let build ~branches =
         let readings =
           List.map
             (fun cname ->
                (cname,
                 Coq_erasure.constructor_index_data ~siblings:index_siblings
                   params params_num cname))
             (if branches then constrs else [])
         in
         let index_mask =
           Coq_erasure.informative_index_mask (List.rev param_formals @ ctx)
             formals
         in
         (* each variable with whether it is a proof *)
         let rec classify prefix = function
           | [] -> []
           | (name, ty) :: rest ->
              (name, ty, Coq_typing.check_prop prefix ty)
              :: classify ((name, ty) :: prefix) rest
         in
         let classified = classify ctx vars in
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
             binder_guards ctx vars >>= fun (guards, _) ->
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
           (template_branch indname outer ~data ~index_mask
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

(* The template of the inverse of [indname] in [ctx] at the instance that
   [instance] gives, with the branches of all its constructors
   ([template_stages]). *)
let make_template ctx indname instance =
  match template_stages ctx indname instance with
  | Some stages ->
     stages.ts_build ~branches:true >>= fun template ->
     return (Some template)
  | None -> return None

let inverse_template ctx indname params =
  make_template ctx indname
    (fun params_num args ->
       ([], params, Coq_erasure.index_formals_of args params params_num))

(* The instance of a declaration's template: the declaration's own
   parameters. *)
let declaration_instance params_num args =
  let param_formals = Hhlib.take params_num args in
  (param_formals, mk_vars param_formals, Hhlib.drop params_num args)

(* The value of [name] in [table], one of the caches of the declarations,
   with the value built by [make ()] where [table] has none: the first use
   is the value as built, and a later one the cached value under [refresh].
   Every use adds the axioms of the translation and delivers its structural
   dependencies and the ownership of its lifts to what is being translated,
   as a cached lift does. *)
let cached table refresh name make =
  match Hashtbl.find_opt table name with
  | Some (value, axioms, dependencies) ->
     deliver_dependencies dependencies;
     record_bundle_owners (value, axioms);
     (refresh value, axioms)
  | None ->
     let (built, dependencies) =
       collecting_dependencies (fun () -> compact_axioms (make ()))
     in
     let dependencies = Hhlib.sort_uniq String.compare dependencies in
     Hashtbl.replace table name (fst built, snd built, dependencies);
     deliver_dependencies dependencies;
     built

(* [declaration_template indname], with the template built by [make ()]
   where [declaration_templates] has none. *)
let cached_template indname make =
  cached declaration_templates (Option.map Spec_rules.refresh_template)
    indname make

let declaration_template indname =
  cached_template indname (fun () ->
    make_template [] indname declaration_instance)

(* Whether the declarations state the generic inverse of the family
   [indname], [Prop]-sorted with [prop], where it has a constructor, every
   one among the declarations, and, for a data family, it is not a subset at
   the declaration ([add_def_axioms]): inversion axioms are on for its sort,
   and it is not [eq]. *)
let inversion_switched_on indname ~prop =
  if prop then
    opt_prop_inversion_axioms &&
      indname <> Hhutils.lib_ref_name "core.eq.type"
  else
    opt_inversion_axioms

let optional_scope ctx indname params =
  match Coq_erasure.get_inductive indname with
  | Some (constrs, _, indtype, _) when List.for_all Defhash.mem constrs ->
     if prop_family indtype then
       if not (inversion_switched_on indname ~prop:true) then
         Error "no inversion"
       else if constrs = [] then Error "empty"
       else Ok ()
     else if not (inversion_switched_on indname ~prop:false) then
       Error "no inversion"
     else if with_unique_ids_returned (fun () ->
               skip_refinement_decl_axioms indname)
     then
       Error "subset"
     else
       begin match
         with_unique_ids_returned (fun () ->
           Coq_erasure.classify ~memoized:false ~siblings:index_siblings ctx
             indname params)
       with
       | Coq_erasure.CRegular -> Ok ()
       | Coq_erasure.CEnum _ -> Error "enum"
       | Coq_erasure.CSubset _ -> Error "subset"
       | Coq_erasure.CPropSingleton -> Error "singleton"
       | Coq_erasure.CEmpty -> Error "empty"
       end
  | _ -> Error "no inversion"

(******************************************************************************)
(* The generic inverse and the axioms of a declaration *)

(* The antecedent of the generic inverse of the family of the template [tm]
   applied to [body], what follows the last premise, the statement of the
   subject ([Spec_rules.rule]).  Without Hammer ClosureGuards every
   informative variable is universally quantified, in the order of the
   variables, the subject last, over the premises and the guards the template
   states, in the same order; with it each variable is quantified in turn
   over its guard, and the subject over [body]. *)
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

(* The match of the branch [br] at the targets [targets] with the local
   equalities [local_eqs] ([Spec_rules.match_indices]): the solutions and
   the residuals, [None] where the branch clashes, and what the trial used,
   whether it clashes or not. *)
let match_at ~local_eqs ~targets br =
  match
    Spec_rules.match_indices ~dependent_ctor:Coq_erasure.dependent_ctor
      ~ctor_inductive:Coq_erasure.ctor_inductive ~local_eqs ~targets br
  with
  | (Spec_rules.Match (solved, residual), used) ->
     (Some (solved, residual), used)
  | (Spec_rules.Clash, used) -> (None, used)

(* The match of the index patterns of the branch [br] of the template [tm]
   at its informative index formals, the targets, as the solutions and the
   residuals of a [Spec_rules.Match]: with [simplify] those that
   [Spec_rules.match_indices] gives, and otherwise those of the match that
   states every index equation.  The formals are distinct rigid variables.
   A pattern can mention them inside the translated terms of a stuck index
   or of a constructor's parameters, where the translation applies a lifted
   symbol to them ([Spec_rules.template]), but no pattern is a bare formal,
   since an index of a constructor mentions only the parameters and its
   fields, and the matcher compares a translated term only as a whole, with
   the term of the other side, which for a formal is the formal.  So at
   each pair of a formal and a pattern one step of the matcher applies: a
   pattern that is a bare field, not solved yet, is solved by the formal,
   and any other pattern, a field solved by another formal included, is a
   residual.  No clash occurs, and a clash is
   an internal error: no inverse is a negated atom.  A data family states
   the index equations only with [opt_precise_inversion]: without it the
   match has no equation to solve or to state, and, since [template_branch]
   translates the index patterns either way, the bundle holds the lifts of
   patterns that the inverse does not state. *)
let root_match ~simplify tm br =
  let open Spec_rules in
  let targets =
    List.filter_map
      (function Informative (x, _) -> Some (PVar x) | Proof _ -> None)
      tm.tm_formals
  in
  if List.compare_lengths targets br.br_indices <> 0 then
    internal_error
      (string_of_int (List.length br.br_indices) ^ " indices of "
       ^ br.br_ctor ^ " for " ^ string_of_int (List.length targets)
       ^ " informative index formals");
  if not (opt_precise_inversion || br.br_spine = None) then
    ([], [])
  else if simplify then
    match match_at ~local_eqs:no_local_equalities ~targets br with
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

let weaker_guard_count tm =
  List.fold_left
    (fun count br ->
       let (solved, _) = root_match ~simplify:true tm br in
       count + List.length (Spec_rules.weaker_guards br solved))
    0 tm.Spec_rules.tm_branches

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

(* The formula of the generic inverse of the family of the stages [stages]
   from its template [tm]: under the antecedent of the inverse
   ([inverse_antecedent]), the rule of one alternative that states nothing
   where [inverse_states_nothing], and otherwise of the alternatives of the
   branches of [tm] ([inverse_alternatives]). *)
let inverse_formula stages tm =
  inverse_rule tm
    (if inverse_states_nothing stages then
       [{ Spec_rules.alt_links = []; alt_equations = []; alt_recursive = [] }]
     else
       inverse_alternatives tm)

let generic_inverse indname tm =
  match template_stages [] indname declaration_instance with
  | Some ({ ts_empty = false; _ } as stages)
       when inversion_switched_on indname ~prop:(not stages.ts_data) ->
     Some (inverse_formula stages tm)
  | _ -> None

(******************************************************************************)
(* The cover of a family *)

(* The declaration of the inductive that [ty] is an application of
   ([Coq_erasure.get_inductive]) and the arguments of [ty]; [None] where [ty]
   is no application of an inductive of the declarations. *)
let inductive_application ty =
  match flatten_app ty with
  | (Const c, args) ->
     Option.map (fun decl -> (decl, args)) (Coq_erasure.get_inductive c)
  | _ -> None

(* The position of an index whose type, at the declaration's formal
   parameters, is [ty]: a stable data position where [ty] is a saturated
   application of a data inductive, one outside [Prop] and [SProp], whose
   informativeness is then the same at every instance of the parameters; a
   type index where [ty] is a sort; and not stable otherwise, a parameter
   variable or any other term. *)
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

(* A node of the cover of a family: the names of the declaration's formal
   parameters; the context of those parameters and of the node's variables,
   proofs included, the innermost first; its variables in the order of the
   context, each with what the candidate's antecedent states of it: the
   informative ones, and the proofs of the fields of its splits where the
   candidates state guards ([cover_child]); its target patterns, one per
   informative index position; and whether building it, or a node above
   it, added an axiom that the template does not deliver
   ([cover_child]). *)
type cover_node = {
  nd_params : string list;
  nd_ctx : coqcontext;
  nd_variables : Spec_rules.formal list;
  nd_targets : Spec_rules.pat list;
  nd_side : bool;
}

(* The names of the informative variables among [variables]. *)
let informative_names variables =
  List.filter_map
    (function Spec_rules.Informative (x, _) -> Some x | Proof _ -> None)
    variables

(* Whether the constructor term [c qs fields] of the constructor [c] of
   [I qs], at the fields [fields] of [c] at [qs], is represented by a
   constructor pattern in the context of [node], with the node's
   informative variables and the fields as [varying]
   ([Coq_erasure.constructor_argument_mask]): the reading of the term that
   the child of [c] holds ([cover_child]), with nothing translated and the
   fresh identifiers given back. *)
let split_represented node qs params_num c =
  with_unique_ids_returned (fun () ->
    let (_, fields) =
      Coq_erasure.constructor_index_data ~siblings:index_siblings qs
        params_num c
    in
    Coq_erasure.constructor_argument_mask ~siblings:index_siblings
      ~varying:(informative_names node.nd_variables @ List.map fst fields)
      (List.rev fields @ node.nd_ctx) c (qs @ mk_vars fields) <> None)

(* The constructors of the type [I qs] of the variable [k] of [node], with
   the number of parameters of [I] and [qs], where [k] is at a stable data
   position ([index_position]) of a non-indexed inductive; [None] where it
   is not.  The constructors are all among the declarations: [k] is split
   where a target holds a [PCtor] of [I] at it ([cover_visit]), which
   [read_pat] reads only then, and the declarations only grow until the
   caches that hold the patterns are cleared.  Only the declarations are
   read: whether the constructor term of each constructor is represented
   ([split_represented]: not at [box A], whose constructor is
   [wrap : A -> box A], with [A] a variable of the node) is asked by its
   child ([cover_split]). *)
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
   its type [I qs], whose number of parameters is [params_num]
   ([split_type]).  The fields of [cname] at the parameters [qs], read
   with fresh names ([Coq_erasure.constructor_index_data]), take the place
   of [k] in the context, and [cname qs fields] that of [k] in the types of
   the variables after it.  The constructor term is translated once, by
   [pat_of] with the informative fields as [vars], and the child's targets
   are the node's with that pattern substituted for [k] ([Spec_rules.
   subst_pat]): a target is the pattern of an index term over the node's
   variables, and the pattern of that term with [k] replaced is the pattern
   of the term with the pattern of the replacement substituted, since a
   pattern records the parameters, fields and proofs of each constructor
   from its typed term and the translation of a term over variables
   commutes with substituting a translated term for a variable.  The
   pattern of the constructor term is the constructor over the child's
   informative fields, in order, or the split is an internal error: the
   reading of the telescope at [qs], which says which fields are
   informative, and the translation, which says which arguments the term
   retains, agree, so a child's target holds the spine that the translation
   writes for that term and for every term of that instance whose proof
   arguments it drops ([pat_of]).

   Where the candidates state the guards of the node's variables
   ([guards]), each field is a variable of the child, stated as the generic
   inverse states a formal ([template_stages]): an informative field with
   its guard, and a proof with its proposition as a premise.  Without
   Hammer ClosureGuards a proof is no bound variable, so the proofs of the
   context are replaced by proof casts ([subst_proof]) in the types that
   are translated, the latest first, so that the cast of a proof whose
   type mentions an earlier one is cast in turn; with it the proposition is
   the proof's guard ([binder_guards]), with the proof bound, and nothing is
   cast.  A later variable whose type mentions [k] is stated again, at its
   type with [k] replaced, where it has a guard or is a proof.  Where the
   guards are omitted only the informative fields are variables, with
   none.  So the only translation of a child is that of its constructor
   term and of what its variables state.  The context is walked once, from
   the outermost entry in, and the node's variables alongside it, in the
   same order.

   The child is built on trial ([speculate_translation]) and what its
   translation delivers is dropped ([declaration_cover]), the lifts it
   registers included ([Hashing.without_registrations]).  The entries it
   adds to the caches of the translation stay: a later translation of one
   of its terms is served the child's lift, and no later lift is linked to
   that lift, so with Hammer PredicatePatternRules or Hammer
   DataPatternRules set a problem can lack a link that the problem with
   the switch unset states.  With both unset, the diagnostic
   [Hammer_spec_cover] computes the cover all the same and keeps the
   translation state, so a later [Hammer_dump_transl], [hammer_transl] or
   [Hammer_spec_template] with no [Hammer_cleanup] between can be served
   a child's lift and lack the link too; a problem that [hammer] or the
   hook translates begins with the caches cleared ([begin_problem]) and is
   not affected.  The child is side where it added an axiom that
   is not among the axioms of the template of the family, [delivered] says
   which are, and so is every node below a side one, whose targets hold its
   node's. *)
let cover_child ~guards ~delivered node k (params_num, qs) cname =
  let open Spec_rules in
  let casting = guards && not !opt_closure_guards in
  let (_, fields) =
    Coq_erasure.constructor_index_data ~siblings:index_siblings qs
      params_num cname
  in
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
         let ty = if rewritten then dsubst [(k, lazy ctor)] ty else ty in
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
    >>= fun (ctx, _, unmet, formals, informative) ->
    if unmet <> [] then
      internal_error "a variable of a node out of the order of its context";
    let fields = List.rev informative in
    pat_of ctx ~varying:(informative_names formals) ~vars:fields ctor
    >>= fun p ->
    begin match p with
    | PCtor (d, _, args)
         when d = cname && args = List.map (fun y -> PVar y) fields -> ()
    | _ ->
       internal_error
         ("the constructor term " ^ string_of_coqterm ctor
          ^ " of a split is read as " ^ string_of_pat p)
    end;
    return
      { nd_params = node.nd_params; nd_ctx = ctx;
        nd_variables = List.rev formals;
        nd_targets = List.map (subst_pat k p) node.nd_targets;
        nd_side = node.nd_side }
  in
  let ((child, axioms), _) =
    speculate_translation (fun () -> Hashing.without_registrations build)
  in
  { child with
    nd_side =
      child.nd_side ||
        List.exists (fun (name, _) -> not (delivered name)) (axioms []) }

(* The split of [node] at its variable [k] ([Spec_rules.cover_oracle]):
   [None] where [k] is at no type to split ([split_type]), and otherwise a
   child per constructor [c] of its type [I qs], in declaration order,
   whose builder gives [None] where the constructor term of [c] is not
   represented ([split_represented]), and the child ([cover_child])
   otherwise.  The work of the child is in term nodes ([term_size]) of the
   declarations and of the node, counted with nothing translated or built:
   the nodes of the declared type of [c] (its parameters, fields and
   conclusion, which the reading of [c] instantiates at [qs], which the
   representation check reads, and whose field types the guards of the
   fields translate), the nodes of [qs] (which the constructor term
   [c qs fields] holds and [pat_of] translates), and the nodes of the types
   of the variables of [node] after [k] that mention [k] (in which that
   term replaces [k], and whose guards are translated again); the last two
   are summed once per split and charged with every child. *)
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
                    if split_represented node qs params_num c then
                      Some
                        (cover_child ~guards ~delivered node k (params_num, qs)
                           c)
                    else
                      None) })
          (List.to_seq constrs))

(* The visit of [node] of the cover of the family of the template [tm],
   whose branches solve [root_solved] fields each at the root
   ([root_match]).  The template is refreshed for the visit
   ([Spec_rules.refresh_template]), so that the fields and the subject of
   no two candidates share a name, and put at the node: at its parameters,
   its variables and its targets ([Spec_rules.template_at_targets]).  Every
   branch is matched at the node's targets, with no local equality: a
   branch that clashes is eliminated, and each survivor contributes its
   alternative.  The candidate is the rule of the alternatives under the
   antecedent of the template at the node ([inverse_antecedent]), the
   negated atom where nothing survives, with the consequent of a rule at a
   pattern ([Spec_rules.pattern_consequent]), whose premises are the guards
   and the propositions that the antecedent states: it states nothing that
   the antecedent states, and the conjuncts that all its alternatives share
   once, hoisted out of them, while the generic inverse is assembled as it
   is, so that it states what the inverse it replaces stated.  The
   candidate is the axiom that the family states at the leaf, where the
   rule is emitted ([add_pattern_rules]).  A survivor demands a split of
   [k] where it leaves the residual [k = d(...)] of a variable [k] of the
   targets and a constructor.  The fields that the survivors solve, and
   those whose guards stay uncomputed at a solution, are counted at the
   matches themselves ([Spec_rules.solved_fields]), since the guards of a
   rule are stated at these solutions and nowhere else. *)
let cover_visit tm root_solved node =
  let open Spec_rules in
  let at =
    template_at_targets (refresh_template tm) ~params:node.nd_params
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
         let (matched, used) =
           match_at ~local_eqs:no_local_equalities ~targets:node.nd_targets
             br
         in
         Option.map
           (fun (solved, residual) ->
              (br, solved, residual, solved_at_root, used))
           matched)
      (List.combine at.tm_branches root_solved)
  in
  let demands =
    List.concat_map
      (fun (_, _, residual, _, _) ->
         List.filter_map
           (function (PVar k, PCtor _) -> Some k | _ -> None)
           residual)
      survivors
  in
  let alternatives =
    List.map
      (fun (br, solved, residual, _, _) ->
         alternative ~subject:at.tm_subject br solved residual)
      survivors
  in
  let consequent = pattern_consequent ~premises alternatives in
  let rule = rule ~outer:(inverse_antecedent at) ~atom:at.tm_atom consequent in
  { vs_demands = Hhlib.sort_uniq String.compare demands;
    vs_size = size rule;
    vs_clauses = Option.map fst (clause_estimate Positive rule);
    vs_candidate =
      { cd_variables = node.nd_variables;
        cd_survivors = List.map (fun (br, _, _, _, _) -> br.br_ctor) survivors;
        cd_eliminated =
          List.length tm.tm_branches - List.length survivors;
        cd_solved =
          List.fold_left
            (fun n (_, solved, _, solved_at_root, _) ->
               n + List.length solved - solved_at_root)
            0 survivors;
        cd_fields =
          List.fold_left
            (fun fields (br, solved, _, _, _) ->
               let computing =
                 List.filter
                   (function (_, PVar _) -> false | _ -> true)
                   solved
               in
               { sf_solved = fields.sf_solved + List.length solved;
                 sf_weaker =
                   fields.sf_weaker
                   + List.length (weaker_guards br computing) })
            { sf_solved = 0; sf_weaker = 0 } survivors;
        cd_dependent =
          List.exists
            (fun (_, _, _, _, used) -> used.dependent_injectivity)
            survivors;
        cd_recursive =
          List.concat_map (fun alt -> alt.alt_recursive) alternatives;
        cd_states_nothing = (consequent = Nothing);
        cd_side = node.nd_side;
        cd_rule = rule } }

(* Whether the candidate [candidate] at the targets [targets] of a cover
   is emitted: the conditions of [Spec_rules.emission], with the finiteness
   and the constructors' inductives that the kernel records, the same for a
   [Prop]-sorted family and for a data family.  They do not read the
   switches of the pattern rules, which select only the families whose
   rules the translation states ([pattern_rules_switched_on]).  A family
   has a cover only where it states the generic inverse
   ([optional_scope]). *)
let pattern_rule_emission ~targets candidate =
  Spec_rules.emission ~finite:Coq_erasure.finite_inductive
    ~ctor_inductive:Coq_erasure.ctor_inductive ~targets candidate

(* The cover of the family [indname], a data family with [data], whose
   arity telescope is [args], parameters first, and whose informative index
   positions are [positions]: the template of the declaration
   ([declaration_template]) at the root, the informative index formals,
   walked ([Spec_rules.walk_cover]) under the limits of [Coq_transl_opts]:
   the allowances are the factors times the size and the clause estimate
   of the generic inverse
   ([generic_inverse], measured with its identifiers given back), no clause
   allowance where that estimate is unknown.  The context of the root is
   [args] renamed to the formals of the template.  Every candidate is
   charged, so the cover is the same whichever switch of the pattern rules
   is set.  A split translates the constructor terms of its children and
   what their variables state ([cover_child]): the variables are stated as
   the generic inverse states its formals, the guards omitted where Hammer
   InversionGuardOmission omits them, and the visits translate nothing.
   The axioms that the template delivers, against which a child is side,
   are those of its entry in [declaration_templates], which the template
   has once [declaration_template] returns.  What the cover adds to the
   translation is the template's ([declaration_cover]). *)
let make_cover indname ~data args positions =
  let open Spec_rules in
  declaration_template indname >>= function
  | None -> internal_error ("no template of " ^ indname)
  | Some tm ->
     let inverse =
       match
         with_unique_ids_returned (fun () ->
           Option.map
             (fun inverse ->
                (size inverse, clause_estimate Positive inverse))
             (generic_inverse indname tm))
       with
       | Some measures -> measures
       | None -> internal_error ("no generic inverse of " ^ indname)
     in
     let limits =
       { lm_depth = !opt_spec_depth;
         lm_size = saturating_mul !opt_spec_family_size_factor (fst inverse);
         lm_clauses =
           Option.map
             (fun (clauses, _) ->
                saturating_mul !opt_spec_family_clause_factor clauses)
             (snd inverse);
         lm_work = !opt_spec_cover_work }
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
       { nd_params = List.map formal_name tm.tm_params;
         nd_ctx =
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
       match Hashtbl.find_opt declaration_templates indname with
       | Some (_, axioms, _) ->
          let names = Hashtbl.create 64 in
          List.iter (fun (name, _) -> Hashtbl.replace names name ())
            (axioms []);
          Hashtbl.mem names
       | None -> internal_error ("no cached template of " ^ indname)
     in
     let cover =
       walk_cover limits
         { co_targets = (fun node -> node.nd_targets);
           co_work =
             (fun node ->
                visit_work tm ~local_eqs:no_local_equalities
                  ~targets:node.nd_targets);
           co_visit = cover_visit tm root_solved;
           co_split = cover_split ~guards ~delivered }
         root
     in
     incr covers_computed;
     return { fc_data = data; fc_positions = positions; fc_cover = cover }

(* The positions of the informative indices of a family whose arity
   telescope is [args], its [params_num] parameters first, at the
   declaration's formal parameters ([index_position]), in order. *)
let informative_positions args params_num =
  let index_formals = Hhlib.drop params_num args in
  List.filter_map
    (fun ((_, ty), informative) ->
       if informative then Some (index_position ty) else None)
    (List.combine index_formals
       (Coq_erasure.informative_index_mask
          (List.rev (Hhlib.take params_num args)) index_formals))

let declaration_cover indname =
  match Coq_erasure.get_inductive indname with
  | None -> return (Error "not an inductive")
  | Some (_, params_num, arity, _) ->
     let args = Coq_typing.get_type_args arity in
     let param_formals = Hhlib.take params_num args in
     let index_formals = Hhlib.drop params_num args in
     let ctx = List.rev param_formals in
     match optional_scope ctx indname (mk_vars param_formals) with
     | Error reason -> return (Error reason)
     | Ok () ->
        let positions = informative_positions args params_num in
        if index_formals = [] then
          return (Error "no index")
        else if List.for_all (( = ) Not_stable) positions then
          return (Error "no stable index")
        else
          cached declaration_covers
            (fun fc ->
               { fc with fc_cover = Spec_rules.refresh_cover fc.fc_cover })
            indname
            (fun () ->
               make_cover indname
                 ~data:(not (prop_family arity))
                 args positions)
          >>= fun fc -> return (Ok fc)

let leaf_emission lf =
  match lf.Spec_rules.lf_visit with
  | Some v ->
     pattern_rule_emission ~targets:lf.Spec_rules.lf_targets
       v.Spec_rules.vs_candidate
  | None -> Error "root"

let take_cover_count () =
  let count = !covers_computed in
  covers_computed := 0;
  count

(* The generic inverse [$_inversion_<indname>] of the family [indname] of the
   declarations, assembled from the template at the declaration
   ([declaration_template]): the rule of the alternatives of its branches
   ([inverse_alternatives]) under its antecedent ([inverse_antecedent]), in
   place, the only inverse of the family whatever the setting of Hammer
   InversionSimplification.  There is no inverse unless every constructor is
   among the declarations: search filters can omit a constructor
   independently of its inductive, and exhaustiveness over a partial list of
   constructors would be unsound.  Two shapes are decided from the first
   stage of the template, before anything is translated ([template_stages]):
   a family with no constructor has no inverse, and a [Prop]-sorted family
   with no parameter and no index that has a constructor has the inverse
   [$True] under its antecedent, one alternative that states nothing, with
   the outer part built alone and no constructor read ([inverse_formula]).
   The inverse of any other family is assembled from the template as built
   by the stages of this call where no use of the template precedes the
   inverse since the caches of the declarations were last cleared, and
   otherwise from the cached template refreshed, with its axioms delivered
   again; the identifiers that the first stage drew here, the arity
   telescope and the subject's name [X<id>], then go unused. *)
let add_inversion_axioms indname =
  debug 2 (fun () -> print_endline ("add_inversion_axioms: " ^ indname));
  let axiom stages tm =
    add_axiom
      (mk_axiom ("$_inversion_" ^ indname) (inverse_formula stages tm))
  in
  match template_stages [] indname declaration_instance with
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
   data: for each leaf of its cover ([declaration_cover]) whose rule is
   emitted ([leaf_emission]), the axiom [$_inversion_<indname>$<n>] of the
   leaf's candidate, [n] its ordinal.  A family that has no cover has
   none. *)
let add_pattern_rules indname =
  declaration_cover indname >>= function
  | Error _ -> return ()
  | Ok fc ->
     List.fold_left
       (fun added lf ->
          match leaf_emission lf, lf.Spec_rules.lf_visit with
          | Ok (), Some v ->
             added >>
               add_axiom
                 (mk_axiom
                    (Printf.sprintf "$_inversion_%s$%d" indname
                       lf.Spec_rules.lf_ordinal)
                    v.Spec_rules.vs_candidate.Spec_rules.cd_rule)
          | _ -> added)
       (return ()) fc.fc_cover.Spec_rules.cv_leaves

(* Whether the translation states the rules at the patterns of a family,
   [Prop]-sorted with [prop]: Hammer PredicatePatternRules selects the
   [Prop]-sorted families, and Hammer DataPatternRules the data families. *)
let pattern_rules_switched_on ~prop =
  if prop then !opt_predicate_pattern_rules else !opt_data_pattern_rules

(* The generic inverse of the family [indname], [Prop]-sorted with [prop],
   followed, where its switch is set ([pattern_rules_switched_on]), by its
   rules at the patterns of its cover ([add_pattern_rules]).  The inverse
   is built first: building the cover takes the template from the cache of
   the declarations, refreshed, and the inverse is assembled from the
   template as built where nothing asked for it before. *)
let add_inverse_and_pattern_rules indname ~prop =
  add_inversion_axioms indname >>= fun () ->
  if pattern_rules_switched_on ~prop then add_pattern_rules indname
  else return ()

(******************************************************************************)
(* The local facts of the hypotheses *)

let register_hypotheses names =
  local_equalities := None;
  List.iter
    (fun name ->
       if not (Hashtbl.mem local_hypotheses name) then
         Hashtbl.add local_hypotheses name (Hashtbl.length local_hypotheses))
    names

(* The registered hypotheses in the order of their registration. *)
let registered_hypotheses () =
  List.map snd
    (List.sort compare
       (Hashtbl.fold (fun name position acc -> (position, name) :: acc)
          local_hypotheses []))

let take_hyp_template_count () =
  let count = !hyp_templates_started in
  hyp_templates_started := 0;
  count

let keeping_counts f =
  let covers = !covers_computed in
  let templates = !hyp_templates_started in
  Fun.protect f
    ~finally:(fun () ->
      covers_computed := covers;
      hyp_templates_started := templates)

let local_fact_decision name = Hashtbl.find_opt local_fact_decisions name

(* Whether [name] is a local assumption of the goal's context: a registered
   hypothesis ([register_hypotheses]) whose raw definition [Hammer_main]
   gives as opaque, with no body, where a local definition is transparent,
   with its value. *)
let local_assumption name =
  Hashtbl.mem local_hypotheses name &&
    match Hashtbl.find_opt raw_defs name with
    | Some (_, opaque, _, _, _, _) -> opaque
    | None -> false

(* The equality that the hypothesis [name] states, as [(name, s, t)], where
   it is a local assumption ([local_assumption]) whose type is [@eq A s t]
   at a data position ([index_position]): [A] is a saturated application of
   a data inductive, outside [Prop] and [SProp], as written, nothing
   unfolded.  [s] and [t] are the sides of the equation that the
   translation reads the type as, those of the axiom of [name].  The raw
   type is read first, so that no declaration is converted for a
   hypothesis of another type, and the carrier is classified with the
   fresh identifiers given back. *)
let local_equality name =
  if not (local_assumption name) then None
  else
    match Hashtbl.find_opt raw_defs name with
    | None -> None
    | Some (_, _, _, ty, _, _) ->
       match
         with_unique_ids_returned (fun () ->
           Option.map index_position
             (Coq_convert.equality_carrier (peek_hhterm ty)))
       with
       | Some Data_position ->
          begin match coqdef_type (Defhash.find name) with
          | Equal (s, t) -> Some (name, s, t)
          | _ -> None
          end
       | Some (Type_index | Not_stable) | None -> None

(* The unconditional equalities of the goal's context: those of the
   registered hypotheses ([local_equality]), in the order of their
   registration, collected once for the hypotheses registered. *)
let context_equalities () =
  match !local_equalities with
  | Some equalities -> equalities
  | None ->
     let equalities =
       List.filter_map local_equality (registered_hypotheses ())
     in
     local_equalities := Some equalities;
     equalities

(* The family of the type [ty] of the hypothesis [name] where its
   translation states a local fact ([add_local_fact]): its name, its
   constructors, the number of its parameters, its arity and whether it is
   a data family; the reason otherwise.  It is decided on [name] and [ty]
   alone, before anything is translated, with the fresh identifiers given
   back.  Hammer LocalFacts is set; [name] is a local assumption
   ([local_assumption]); [ty] is a saturated occurrence [I p u] of a family
   ([Coq_erasure.saturated_occurrence]); [I] states its generic inverse at
   [p] ([optional_scope]: it is not [eq], every constructor is among the
   declarations, and a data family is regular at [p]: neither an
   enumeration, a subset, a singleton nor empty there); its inverse says
   something of its constructors, so it is no [Prop]-sorted family with no
   parameter and no index ([inverse_states_nothing]); the arity telescope
   that the template is built over ([Coq_typing.get_type_args]) is as long
   as the one the occurrence is read by; an informative index at a type
   comes with one at a stable data position ([informative_positions]); and
   a family with no informative index has one constructor: there is no
   index to specialize its inverse at, which for one constructor is its
   full fact.  A connective that [Coq_convert] lowers to a formula is no
   application of a family, and an assumption of [eq] has no inverse. *)
let local_fact_family name ty =
  if not !opt_local_facts then Error "switched off"
  else if not (local_assumption name) then Error "not a local assumption"
  else
    with_unique_ids_returned (fun () ->
      match Coq_erasure.saturated_occurrence ty with
      | None -> Error "not a family"
      | Some (indname, params, _) ->
         match Coq_erasure.get_inductive indname with
         | None -> Error "not a family"
         | Some (constrs, params_num, arity, _) ->
            match optional_scope [] indname params with
            | Error why -> Error why
            | Ok () ->
               let args = Coq_typing.get_type_args arity in
               let data = not (prop_family arity) in
               if List.length args <> Coq_erasure.telescope_length arity then
                 Error "arity"
               else if not data && args = [] then
                 Error "states nothing"
               else
                 let positions = informative_positions args params_num in
                 if List.mem Type_index positions &&
                      not (List.mem Data_position positions)
                 then
                   Error "type index"
                 else if positions = [] &&
                           List.compare_length_with constrs 1 <> 0
                 then
                   Error "no index"
                 else
                   Ok (indname, constrs, params_num, arity, data))

(* The formula of the typing axiom [$_typeof_<n>] that [add_typing_axiom]
   states of [n] at [ty], [None] where it states none.  The translation is
   made on trial and dropped ([speculate_translation]), with the lifts it
   registers and the entries it adds to the caches of the translation
   ([Hashing.tentative_lifts]), since the axiom belongs to the bundle of
   [n]. *)
let typing_formula n ty =
  let ((((), axioms), retract), speculation) =
    speculate_translation (fun () ->
      Hashing.tentative_lifts (fun () -> add_typing_axiom n ty))
  in
  discard_speculation speculation;
  retract ();
  List.assoc_opt ("$_typeof_" ^ n) (axioms [])

(* The typing axioms of the hypotheses that are solutions in [solved], each
   once, in the order of their names ([typing_formula]): a guard at such a
   solution that is one of them is stated by the problem already.  The
   nodes of each type are charged with [charge] before it is translated,
   and where [charge] refuses them there is [None]. *)
let stated_typings ~charge solved =
  List.fold_left
    (fun stated n ->
       Option.bind stated (fun stated ->
         let ty = coqdef_type (Defhash.find n) in
         if charge (term_size ty) then
           match typing_formula n ty with
           | Some typing -> Some (typing :: stated)
           | None -> Some stated
         else
           None))
    (Some [])
    (Hhlib.sort_uniq String.compare
       (List.filter_map
          (fun (_, p) ->
             match Spec_rules.term_of_pat p with
             | Const n when Hashtbl.mem local_hypotheses n && Defhash.mem n ->
                Some n
             | _ -> None)
          solved))

(* The work of reading the declarations of a local fact: the nodes of the
   declared types of the constructors [constrs] and of the terms
   [terms]. *)
let declaration_nodes constrs terms =
  List.fold_left (fun nodes t -> nodes + term_size t)
    (List.fold_left
       (fun nodes c -> nodes + term_size (coqdef_type (Defhash.find c)))
       0 constrs)
    terms

(* The node of a layer of a local fact ([Spec_rules.layer]): the family of
   its template and the solutions of the matches of its survivors. *)
type fact_node = {
  fn_family : string;
  fn_solved : (string * Spec_rules.pat) list;
}

(* The template of the family [family] of the mutual block of a hypothesis
   at the parameters of the hypothesis, built on trial in the trial of the
   hypothesis ([local_fact_build]): whether the family is a data family,
   the template, with the axioms of its translation, and the trial, kept
   or dropped with the fact. *)
type sibling_trial = {
  sb_family : string;
  sb_template : (bool * Spec_rules.template) option;
  sb_axioms : fol_axioms -> fol_axioms;
  sb_retract : unit -> unit;
  sb_speculation : speculation;
}

(* What the hypothesis [name] of a family [indname], data with [data],
   states of itself at the parameters [params] and the indices [indices] of
   its type ([Spec_rules.local_fact]), with the layers of its chain, and
   the axioms of its translation.
   The template is that of the inverse of [indname] at [params]
   ([inverse_template]), whose index formals stand for [indices]; the
   indices are read as the result indices of a constructor are
   ([Coq_erasure.read_occurrence]), and the targets are the patterns of the
   informative ones ([pat_of], with no pattern variable).  The sides of the
   equalities [equalities] are read by [pat_of] in the same way, as
   written, with no exposure: their translations are those of the axioms of
   the equalities, and prepared once for the matches of every layer
   ([Spec_rules.prepare_local_equalities]).  They are read for each
   hypothesis, in its trial, and not once for the goal: a discarded trial
   must leave nothing, and a reading shared by the hypotheses would
   outlive the trial that made it.

   A layer is the template of its family at its targets: each branch is put
   at the targets ([Spec_rules.branch_at_targets]) and matched there with
   those equalities as the local equalities ([match_at]): a branch that
   clashes is eliminated, and a survivor gives its alternative
   ([Spec_rules.alternative]), with the subject of the layer in the place
   of the subject of a data family in the equation of its spine, and
   whether its match simplifies the generic branch
   ([Spec_rules.simplifies]).  The subject of the first layer is [name];
   that of a layer of a recursive entry is the field of the entry, or its
   solution where the layer above solved it.  A layer of a [Prop]-sorted
   family has no subject, and its alternatives have no such equation.  The
   typings that the problem states are those of the hypotheses among the
   solutions ([stated_typings]).  A layer of a recursive entry takes the
   template of its family through [Spec_rules.refresh_template], once its
   work is charged, so that its fields are fresh, and its targets are the
   index patterns of the entry, at which the fields of the layers above are
   rigid; nothing is translated again.

   A recursive entry of another family of the mutual block is matched at
   the template of that family at [params], built where an entry of the
   family is first offered a layer, at most once for the hypothesis, and
   only where it states its generic inverse at [params]
   ([optional_scope]).  The nodes of the declared types of its
   constructors and of [params] are charged first, as the declarations of
   the hypothesis are ([add_local_fact]), and the template is counted
   ([take_hyp_template_count]) and built on trial in the trial of the
   hypothesis ([speculate_translation]), with the lifts it registers and
   the entries it adds to the caches of the translation kept tentatively
   ([Hashing.tentative_lifts]).  These templates are kept as a prefix of
   the order they were built in ([register_hypotheses]): up to the last one
   that a layer of the fact is matched at, each trial is committed into
   that of the hypothesis, in that order, and its axioms are among those of
   the fact; the trials built after it are discarded, the last first, and
   their lifts and cache entries retracted.

   The bounds are those of [Coq_transl_opts]; the clause allowance is
   relative to the clause estimate of the generic inverse at [params]
   ([inverse_rule]), whose index formals, universally quantified, count
   the clauses of its instance at [indices], and there is none where that
   estimate is unknown.  The work of the matches of every layer
   ([Spec_rules.visit_work], which counts the targets at their unfolding by
   the equalities) and of the typings is charged with [charge] before they
   are made, and where it is refused at the first layer there is no fact,
   and at a later one the layer is refused ([Spec_rules.local_fact]); the
   work of reading and preparing the equalities is the caller's
   ([add_local_fact]). *)
let local_fact_build name ~charge ~data ~equalities indname arity params_num
      params indices =
  let open Spec_rules in
  let read = pat_of [] ~varying:[] ~vars:[] in
  inverse_template [] indname params >>= function
  | None -> internal_error ("no template of " ^ indname)
  | Some tm ->
     let index_formals =
       Coq_erasure.index_formals_of (Coq_typing.get_type_args arity) params
         params_num
     in
     let indices =
       Coq_erasure.read_occurrence ~siblings:index_siblings [] index_formals
         indices
     in
     if List.compare_lengths indices tm.tm_formals <> 0 then
       internal_error ("the indices of " ^ name ^ " for its template");
     mapM read
       (List.filter_map
          (function (Informative _, index) -> Some index | (Proof _, _) -> None)
          (List.combine tm.tm_formals indices))
     >>= fun targets ->
     mapM
       (fun (e, s, t) ->
          read s >>= fun l -> read t >>= fun r -> return (e, l, r))
       equalities
     >>= fun local_eqs ->
     let local_eqs = prepare_local_equalities local_eqs in
     (* the layer of the template [tm] of [family], data with [data], at
        [targets] with the subject that [subject] gives, [tm] taken with
        fresh fields where [fresh]; [None] where its work is refused, which
        is charged before anything of the layer is made *)
     let layer_at family tm ~fresh ~data ~subject ~targets =
       if not (charge (visit_work tm ~local_eqs ~targets)) then None
       else
         let tm = if fresh then refresh_template tm else tm in
         let (alt_subject, at_subject) =
           match tm.tm_subject, subject () with
           | Some x, Some s when data -> (Some x, simple_subst x s)
           | _ -> (None, Fun.id)
         in
         let trials =
           List.map
             (fun br ->
                let br = branch_at_targets tm ~targets br in
                (br, match_at ~local_eqs ~targets br))
             tm.tm_branches
         in
         let survivors =
           List.filter_map
             (fun (br, (matched, _)) ->
                Option.map
                  (fun (solved, residual) ->
                     let alt =
                       alternative ~subject:alt_subject br solved residual
                     in
                     ({ alt with
                        alt_equations = List.map at_subject alt.alt_equations },
                      simplifies ~targets br solved residual, solved))
                  matched)
             trials
         in
         let solved =
           List.concat_map (fun (_, _, solved) -> solved) survivors
         in
         Option.map
           (fun stated ->
              { ly_node = { fn_family = family; fn_solved = solved };
                ly_targets = targets;
                ly_constructors = List.length tm.tm_branches;
                ly_stated = stated;
                ly_survivors =
                  List.map (fun (alt, simplified, _) -> (alt, simplified))
                    survivors;
                ly_used = List.map (fun (_, (_, used)) -> used) trials })
           (stated_typings ~charge solved)
     in
     let siblings = ref [] in
     (* the template of the family [family] of the block, with whether it is
        a data family; [Error ()] where the work of its declarations is
        refused *)
     let template_of family =
       if family = indname then Ok (Some (data, tm))
       else
         match List.find_opt (fun sb -> sb.sb_family = family) !siblings with
         | Some sb -> Ok sb.sb_template
         | None ->
            match Coq_erasure.get_inductive family with
            | Some (constrs, _, sibling_arity, _)
                 when optional_scope [] family params = Ok () ->
               if not (charge (declaration_nodes constrs params)) then
                 Error ()
               else begin
                 incr hyp_templates_started;
                 let (((sibling, axioms), retract), speculation) =
                   speculate_translation (fun () ->
                     Hashing.tentative_lifts (fun () ->
                       inverse_template [] family params))
                 in
                 let sibling_data = not (prop_family sibling_arity) in
                 let sb =
                   { sb_family = family;
                     sb_template =
                       Option.map (fun tm -> (sibling_data, tm)) sibling;
                     sb_axioms = axioms; sb_retract = retract;
                     sb_speculation = speculation }
                 in
                 siblings := sb :: !siblings;
                 Ok sb.sb_template
               end
            | _ -> Ok None
     in
     let offer node re =
       match template_of re.re_family, re.re_indices with
       | Error (), _ -> Refused
       | Ok None, _ | _, None -> No_layer
       | Ok (Some (data, tm)), Some targets ->
          let subject () =
            Option.map
              (fun y ->
                 match List.assoc_opt y node.fn_solved with
                 | Some p -> term_of_pat p
                 | None -> Var y)
              re.re_subject
          in
          match layer_at re.re_family tm ~fresh:true ~data ~subject ~targets
          with
          | Some layer -> Layer layer
          | None -> Refused
     in
     let chain =
       match
         layer_at indname tm ~fresh:false ~data
           ~subject:(fun () -> Some (Const name)) ~targets
       with
       | None ->
          { lc_fact = No_fact "work"; lc_layers = []; lc_equalities = [];
            lc_cut = None }
       | Some root ->
          let limits =
            { ll_survivors = !opt_spec_hyp_survivors;
              ll_layers = !opt_spec_hyp_layers;
              ll_size = !opt_spec_hyp_size;
              ll_clauses =
                Option.map
                  (fun (clauses, _) ->
                     min !opt_spec_hyp_clause_cap
                       (saturating_mul !opt_spec_hyp_clause_factor clauses))
                  (clause_estimate Positive
                     (inverse_rule tm (inverse_alternatives tm))) }
          in
          local_fact limits ~finite:Coq_erasure.finite_inductive
            ~ctor_inductive:Coq_erasure.ctor_inductive ~local_eqs offer root
     in
     (* the templates of the other families, the last built first: those
        built after the last one a layer of the fact is matched at are
        dropped, in that order *)
     let rec kept = function
       | sb :: earlier
            when not (List.exists
                        (fun l -> l.ly_node.fn_family = sb.sb_family)
                        chain.lc_layers) ->
          discard_speculation sb.sb_speculation;
          sb.sb_retract ();
          kept earlier
       | siblings -> siblings
     in
     List.fold_left
       (fun m sb ->
          commit_speculation sb.sb_speculation;
          m >>= fun () -> ((), sb.sb_axioms))
       (return ()) (List.rev (kept !siblings))
     >>= fun () ->
     return chain

(* The local fact of the hypothesis [name] of the type [ty]: where the type
   is admitted ([local_fact_family]), the fact of the chain of
   [local_fact_build], [Spec_rules.local_fact], at the unconditional
   equalities of the context ([context_equalities]), collected at the
   first hypothesis admitted, out of any trial, since collecting them
   converts declarations and translates nothing, as the axiom
   [$_hinv_<name>$<indname>$<e1>...$<en>] ([Atp_names.hinv_name]),
   [e1 ... en] the equalities that the trials of the layers of the fact
   consulted, sorted, a closed formula with no antecedent.  The work of
   reading the declarations, the nodes of the declared type of every
   constructor, of the parameters and the indices of [ty] and of the two
   sides of every equality of the context, for reading and preparing them,
   is charged before anything is built ([register_hypotheses]), and over
   [opt_spec_hyp_work] no template is started.  A template that is started
   is counted ([take_hyp_template_count]) and built on trial
   ([speculate_translation]), with the lifts it registers and the entries
   it adds to the caches of the translation kept tentatively
   ([Hashing.tentative_lifts]), and so is the reading of the equalities,
   which each hypothesis makes in its own trial.  It is committed together
   with the fact: what it delivers is delivered, its lifts stay registered
   and its cache entries stay, and its axioms, those of every branch, join
   the bundle with the fact, as do those of the templates of the other
   families of the block that it keeps ([local_fact_build]).  Where there
   is no fact it is discarded, its lifts, its cache entries and the
   structural dependencies it recorded for lift symbols retracted, and it
   adds no axiom: a later translation of one of its terms mints the lifts
   of the term, and a later arrow type delivers the dependencies of
   [$_arrow], as it would with the switch unset ([register_hypotheses]).
   The conjecture is not read.  With the decision log on
   ([Coq_erasure.log_decision]) each registered hypothesis
   that Hammer LocalFacts reads has a line "local_fact", its name, its
   family, the record of the first layer ("full", "common" or "none") and
   the reason, for a full fact whose chain a bound stopped "chain <bound>",
   the bound "layers", "work", "size" or "clauses", and for a fact its
   size, its clause estimate and its layers ("size=<n>", "clauses=<k>",
   "layers=<l>"), the fields of its decision ([local_fact_decision]). *)
let add_local_fact name ty =
  let decide d =
    Hashtbl.replace local_fact_decisions name d;
    Coq_erasure.log_decision (fun () ->
      ["local_fact"; name; Option.default "-" d.hd_family;
       d.hd_record; d.hd_reason]
      @ match d.hd_fact with
        | Some (fm, layers) ->
           ["size=" ^ string_of_int (Spec_rules.size fm);
            "clauses="
            ^ (match Spec_rules.clause_estimate Positive fm with
               | Some (clauses, _) -> string_of_int clauses
               | None -> "-");
            "layers=" ^ string_of_int layers]
        | None -> [])
  in
  let none family why =
    decide { hd_family = family; hd_record = "none"; hd_reason = why;
             hd_fact = None; hd_equalities = [] }
  in
  match local_fact_family name ty with
  | Error why ->
     if !opt_local_facts && Hashtbl.mem local_hypotheses name then
       none None why;
     return ()
  | Ok (indname, constrs, params_num, arity, data) ->
     let (params, indices) =
       match Coq_erasure.saturated_occurrence ty with
       | Some (_, params, indices) -> (params, indices)
       | None -> internal_error ("the type of " ^ name ^ " read again")
     in
     let equalities = context_equalities () in
     let work = ref 0 in
     let charge nodes =
       work := !work + nodes;
       !work <= !opt_spec_hyp_work
     in
     let declarations =
       declaration_nodes constrs
         (params @ indices
          @ List.concat_map (fun (_, s, t) -> [s; t]) equalities)
     in
     if not (charge declarations) then begin
       none (Some indname) "work";
       return ()
     end else begin
       incr hyp_templates_started;
       let (((chain, axioms), retract), speculation) =
         speculate_translation (fun () ->
           Hashing.tentative_lifts (fun () ->
             local_fact_build name ~charge ~data ~equalities indname arity
               params_num params indices))
       in
       let layers = List.length chain.Spec_rules.lc_layers in
       let emit record why fm =
         decide { hd_family = Some indname; hd_record = record;
                  hd_reason = why; hd_fact = Some (fm, layers);
                  hd_equalities = chain.lc_equalities };
         if get_free_varnames fm <> [] then
           internal_error ("a free variable in the local fact of " ^ name);
         commit_speculation speculation;
         (chain, axioms) >>= fun _ ->
         add_axiom
           (mk_axiom
              (Atp_names.hinv_name
                 { Atp_names.hinv_owner = name; hinv_ind = indname;
                   hinv_eqs = chain.lc_equalities })
              fm)
       in
       match chain.lc_fact with
       | Spec_rules.Full_fact fm ->
          emit "full"
            (match chain.lc_cut with
             | Some bound -> "chain " ^ bound
             | None -> "")
            fm
       | Spec_rules.Common_fact (why, fm) ->
          emit "common" why fm
       | Spec_rules.No_fact why ->
          none (Some indname) why;
          discard_speculation speculation;
          retract ();
          return ()
     end

let add_def_axioms ((name, value, ty, srt) as def) =
  debug 2 (fun () -> print_endline ("add_def_axioms: " ^ name));
  match value with
  | IndType(_, constrs, params_num) ->
     if srt = SortProp then
       (prop_to_formula [] ty) >>= fun r ->
       add_axiom (mk_axiom name r)
     else
       begin
         if prop_family ty then
           begin
             begin
               if inversion_switched_on name ~prop:true then
                 (* Status quo structural axiom: propositional inversion remains
                    the exhaustiveness principle used after losing the old
                    packaged case split; this is covered by the split/disjunctive
                    case interderivability theorem. *)
                 add_inverse_and_pattern_rules name ~prop:true
               else
                 return ()
             end >>
             if not opt_omit_toplevel_prop_typing_axioms then
               add_typing_axiom name ty
             else
               return ()
           end
        else
          begin
            let skip_refinement_decl = skip_refinement_decl_axioms name in
            (* Structural equations need the telescopes of just their named
               constructors. Exhaustiveness below needs the full inventory. *)
            let available =
              List.mapi (fun ordinal name -> (ordinal, name)) constrs
              |> List.filter (fun (_, name) -> Defhash.mem name)
            in
            (if skip_refinement_decl then
               return ()
             else
               List.fold_left
                 (fun acc (_, c) -> add_injection_axioms params_num c >> acc)
                 (return ()) available) >>
            add_constructor_discrimination name (List.length constrs) available >>
            add_typing_axiom name ty >>
            if inversion_switched_on name ~prop:false &&
                 not skip_refinement_decl
            then
              (* Status quo structural axiom: inversion remains the emitted
                 exhaustiveness principle; the split/disjunctive-case
                 interderivability theorem justifies relying on it after the old
                 packaged case disjunction is no longer emitted. *)
              add_inverse_and_pattern_rules name ~prop:false
            else
              return ()
          end
      end
  | _ ->
     begin
       if srt = SortProp then
         prefix_formula name (statement_prefix [] ty) >>= fun (r, atoms) ->
         log_prefix_atoms name atoms;
         add_axiom (mk_axiom name r)
       else
         add_typing_axiom name ty >> add_def_eq_axiom def
     end >>= fun () ->
     add_local_fact name ty

(***************************************************************************************)
(* Axioms hash *)

module Axhash = struct
  let axhash = Hashtbl.create 1024
  let clear () = Hashtbl.clear axhash
  let add name lst =
    if Hashtbl.mem axhash name then
      failwith ("Axhash.add: " ^ name);
    Hashtbl.add axhash name lst
  let remove name = Hashtbl.remove axhash name
  let mem name = Hashtbl.mem axhash name
  let find name =
    try Hashtbl.find axhash name with Not_found -> failwith ("Axhash.find: " ^ name)
end

(***************************************************************************************)
(* Translation *)

let as_translation name make =
  wf_mark := false;
  proof_case_counter := 0;
  log 1 ("translate: " ^ name);
  let previous_owner = !translation_owner in
  translation_owner := name;
  Fun.protect ~finally:(fun () -> translation_owner := previous_owner) make

let translate name =
  compose_axioms
    [as_translation name (fun () ->
       extract_axioms (add_def_axioms (Defhash.find name)))]

let retranslate lst =
  List.iter
    begin fun name ->
      if not (Axhash.mem name) then
        Axhash.add name (translate name)
    end
    lst

(* With Hammer MutualFixpoints, the siblings of the fixpoint blocks that the
   declarations [lst] are defined as ([fixpoint_siblings]): the bundle of a
   definition names them, and states their equations only through theirs. *)
let named_siblings lst =
  if !opt_mutual_fixpoints then
    List.concat_map
      (fun name -> List.filter_map Fun.id (fixpoint_siblings name))
      lst
  else
    []

(* The local fact of the registered proof hypothesis [owner], one whose
   type is a proposition, in its bundle [bundle], with the position of
   [owner] in the order of registration: the axiom named after [owner]
   ([Atp_names.hinv_name]). *)
let proof_fact (owner, bundle) =
  match owner with
  | Some name when Hashtbl.mem local_hypotheses name ->
     Option.bind
       (List.find_opt
          (fun (axiom, _) ->
             match Atp_names.get_hinvs [axiom] with
             | [h] -> h.Atp_names.hinv_owner = name
             | _ -> false)
          bundle)
       (fun fact ->
          if coqdef_sort (Defhash.find name) = SortProp then
            Some (Hashtbl.find local_hypotheses name, fact)
          else None)
  | _ -> None

(* The bundles [bundles] without the local facts of the proof hypotheses
   that repeat the fact of a proof hypothesis earlier in the order of
   registration, up to the names of the bound variables
   ([Hashing.canonical]).  Only the fact axiom is left out: the bundle in
   [Axhash] and the other axioms of the bundle are as they were. *)
let without_repeated_facts bundles =
  match List.filter_map proof_fact bundles with
  | [] | [_] -> bundles
  | facts ->
     let (_, repeated) =
       List.fold_left
         (fun (seen, repeated) (_, (axiom, fm)) ->
            let (_, canonical, _) = Hashing.canonical [] fm in
            if List.mem canonical seen then (seen, axiom :: repeated)
            else (canonical :: seen, repeated))
         ([], []) (List.sort (fun (p, _) (q, _) -> compare p q) facts)
     in
     List.map
       (fun (owner, bundle) ->
          (owner,
           List.filter (fun (axiom, _) -> not (List.mem axiom repeated))
             bundle))
       bundles

(* The bundles a problem of the declarations [lst] composes, each with the
   declaration that owns it: the fixed background axioms, which no
   declaration owns, then the bundles of [lst], of the siblings of their
   fixpoint blocks and of the structural (case-dependency) declarations of
   both.  Every sibling of a block is added, whether a body calls it or not,
   so this is one level, and a problem without such a block is unchanged.
   With Hammer LocalFacts set, a local fact that repeats that of an earlier
   proof hypothesis is left out ([without_repeated_facts]). *)
let problem_bundles lst =
  let siblings = named_siblings lst in
  retranslate siblings;
  let structural =
    List.concat (List.map Case_dependencies.find (lst @ siblings))
  in
  retranslate structural;
  let bundles =
    List.map (fun name -> (Some name, Axhash.find name))
      (Hhlib.sort_uniq String.compare (lst @ siblings @ structural))
  in
  (None, coq_axioms)
  :: (if !opt_local_facts then without_repeated_facts bundles else bundles)

let get_axioms lst = compose_axioms (List.map snd (problem_bundles lst))

let problem_provenance name deps =
  let owners = Hashtbl.create 1024 in
  List.iter
    begin fun (owner, bundle) ->
      List.iter
        begin fun (axiom, _) ->
          let previous = try Hashtbl.find owners axiom with Not_found -> [] in
          Hashtbl.replace owners axiom
            (match owner with Some o -> o :: previous | None -> previous)
        end
        bundle
    end
    (problem_bundles (name :: deps));
  List.sort (fun (x, _) (y, _) -> String.compare x y)
    (Hashtbl.fold
       (fun axiom owners acc ->
          (axiom, Hhlib.sort_uniq String.compare owners) :: acc)
       owners [])

let remove_def name =
  Defhash.remove name;
  Hashtbl.remove raw_defs name;
  Axhash.remove name;
  Case_dependencies.remove name;
  (* Everything attributed to this declaration goes with it.  [remove_def] is
     used together with [reinit] -- not [cleanup] -- to re-translate one
     declaration while keeping the translation caches, so a surviving
     ownership pair would let a later occurrence reuse a lift a fresh process
     would have minted anew, making translation output order-dependent.
     [Lift_dependencies] is keyed by symbol rather than by owner and stays
     consistent with the surviving [coqterm_hash], so it is left alone.

     The caches of the declarations have to go too, whole: none of them records
     which [Defhash] entries it was read from, so there is no way to drop just
     the answers that read this declaration.  Dropping all of them is cheap
     here -- [remove_def] is only ever used before a translation, never inside
     one -- and it is what keeps an answer from surviving the declaration whose
     content the re-translation replaces. *)
  Lift_owners.remove name;
  clear_declaration_caches ()

let cleanup () =
  reset_unique_id ();
  discarded_speculations := 0;
  discarded_speculation_effects := 0;
  Defhash.clear ();
  Hashtbl.clear raw_defs;
  Hashtbl.clear local_hypotheses;
  Hashtbl.clear local_fact_decisions;
  local_equalities := None;
  clear_declaration_caches ();
  Axhash.clear ();
  Case_dependencies.clear ();
  Lift_dependencies.clear ();
  Lift_owners.clear ();
  Hashtbl.clear type_unfolding_hash;
  translation_owner := "";
  Hashtbl.clear reentrant_memberships;
  Hashing.clear coqterm_hash

let reinit_problem defs hyps =
  reinit defs;
  register_hypotheses (List.rev hyps)

let begin_problem defs hyps =
  cleanup ();
  reinit_problem defs hyps

(******************************************************************************)

let output_problem_axioms out name axioms =
  Tptp_out.write_fol_problem out
    (List.remove_assoc name axioms)
    (name, List.assoc name axioms)

let output_problem out name deps =
  output_problem_axioms out name (get_axioms (name :: deps))

let write_problem fname name deps =
  let axioms = get_axioms (name :: deps) in
  let oc = open_out fname in
  (* [flush] inside the body so a write error still reaches the caller, which
     [close_out_noerr] in the finally would swallow. *)
  Fun.protect ~finally:(fun () -> close_out_noerr oc)
    (fun () ->
       ignore (output_problem_axioms (output_string oc) name axioms);
       flush oc)
