(* The axioms monad and the state of a translation: the cache of the lifts,
   the structural theory and the lifts each declaration has available, and
   translations made on trial. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts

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

(* [f] over [lst], left to right *)
let rec mapM f lst =
  match lst with
  | [] -> return []
  | h :: t ->
     f h >>= fun r ->
     mapM f t >>= fun rs ->
     return (r :: rs)

(* [f] on each element of [lst], left to right, for its axioms *)
let iterM f lst =
  List.fold_left (fun acc x -> acc >> f x) (return ()) lst

(* [substvar] for each binding of [env] in turn.  A variable that does not
   occur is skipped, since [substvar] draws fresh names for the binders. *)
let subst_occurring env tm =
  List.fold_left
    (fun tm (name, value) ->
       if var_occurs name tm then substvar name value tm else tm)
    tm env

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

(***************************************************************************************)
(* Coqterms hash *)

(* A translation as the caches keep it ([freeze]), with the lambda lifts its
   axioms define, which every use makes available to the declaration it is in
   ([replay]). *)
type 'a cached_translation = {
  ct_translation : 'a * (fol_axioms -> fol_axioms);
  ct_lambdas : string list;
}

let coqterm_hash : coqterm cached_translation Hashing.coqterms_hash =
  Hashing.create ()

(* Nested anonymous lifts have no definition-style axiom name of their own.
   Keep the enclosing declaration while translating so their structural case
   dependencies are delivered with the declaration that introduced them. *)
let translation_owner = ref ""

(* The lift symbols minted so far that are not determined by the lifted term
   in its context, so that two conversions of one term may give two symbols:
   a proposition in term position, a [let], a cast, and a case cached under a
   key of its occurrence ([find_or_insert_case]).  The set only grows within
   a problem, also by the names of a retracted or discarded translation: a
   name left over can only make a term that mentions it unshared, which
   costs a definition or an atom and never states one wrongly. *)
let unshared_symbols : (string, unit) Hashtbl.t = Hashtbl.create 64

let record_unshared name = Hashtbl.replace unshared_symbols name ()

let unshared_lift name =
  record_unshared name;
  name

(* Whether [tm1], converted from [tm], may differ at another conversion of
   [tm]: whether it mentions an unshared symbol that [tm] does not, as [tm]
   mentions that of a [let] substituted into it.  A lift cached under its
   term states the symbols minted in its body among its axioms and stands as
   its own symbol applied to its free variables.  An arrow over its converted
   domain and codomain, and a schema applied to its converted substitution,
   are cached terms that may mention them, and are then taken as unshared. *)
let converted_apart tm tm1 =
  match List.filter (Hashtbl.mem unshared_symbols) (get_const_names tm1) with
  | [] -> false
  | unshared ->
     let source = get_const_names tm in
     List.exists (fun c -> not (List.mem c source)) unshared

(* The ordinal separates erased proof-case occurrences within one declaration.
   Structurally identical occurrences at the same ordinal in other declarations
   may still share a cached lift, avoiding owner-specific cache growth. *)
let proof_case_counter = ref 0

let fresh_proof_case_key () =
  incr proof_case_counter;
  "$proof-case\000" ^ string_of_int !proof_case_counter

(* Per-translation WF-recursion marker.  Proof-only erasure sets it before
   falling back whenever an Acc/proof-recursive path would otherwise emit an
   unsafe unconditional equation. *)
let wf_mark = ref false

(******************************************************************************)
(* Structural dependencies and lift ownership *)

(* Split equations are meaningful together with the structural theory of the
   type they inspect.  Keep that semantic dependency separately from ordinary
   premise selection so [Coq_transl.get_axioms] can deliver it
   unconditionally. *)
module Case_dependencies = struct
  let table = Hashtbl.create 128
  let clear () = Hashtbl.clear table
  let add owner indname =
    let previous = try Hashtbl.find table owner with Not_found -> [] in
    if not (List.mem indname previous) then
      Hashtbl.replace table owner (indname :: previous)
  let find owner = try Hashtbl.find table owner with Not_found -> []
  let remove owner = Hashtbl.remove table owner
end

(* The lambda lifts each declaration has available: those whose definition
   axioms its bundle holds, so that an instance of one may be stated with its
   symbol ([Transl_terms.remove_lambda]). *)
module Lift_owners = struct
  (* Availability belongs to a (symbol, declaration) pair.  One cached lift may
     be replayed into several declarations; recording only its last owner makes
     schema reuse depend on which declaration happened to be translated last.

     The table is keyed by owner and holds that owner's symbol set, so
     [Coq_transl.remove_def] can drop one declaration's whole ownership in one
     step: the [Coq_transl.remove_def] + [Coq_transl.reinit] diagnostics keep
     the translation caches, and an ownership pair surviving a re-declaration
     would authorize schema reuse that a fresh process would not perform. *)
  let table : (string, (string, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 128
  let clear () = Hashtbl.clear table
  let add names owner =
    let symbols =
      match Hashtbl.find_opt table owner with
      | Some symbols -> symbols
      | None ->
         let symbols = Hashtbl.create 16 in
         Hashtbl.add table owner symbols;
         symbols
    in
    List.iter (fun name -> Hashtbl.replace symbols name ()) names
  let mem name owner =
    match Hashtbl.find_opt table owner with
    | Some symbols -> Hashtbl.mem symbols name
    | None -> false
  let remove owner = Hashtbl.remove table owner
end

(* Hash-consed lifts replay their exact case dependencies on cache hits.  A
   scoped collector records dependencies while constructing a cache miss;
   nested lifts propagate their dependencies to the enclosing cached lift. *)
module Lift_dependencies = struct
  let table = Hashtbl.create 128
  let collectors = ref []
  let clear () = Hashtbl.clear table; collectors := []
  let record indname =
    match !collectors with
    | dependencies :: _ -> dependencies := indname :: !dependencies
    | [] -> ()
  let find name = try Hashtbl.find table name with Not_found -> []
  (* bound tentatively, so that a retracted translation takes the
     dependencies it added with it, also those of a shared symbol such as
     [$_arrow] *)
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
    | Lambda_owner of string list * string

  let collectors = ref []

  let apply = function
    | Case_dependency(owner, indname) -> Case_dependencies.add owner indname
    | Lambda_owner(names, owner) -> Lift_owners.add names owner

  (* During capture, even a nested commit goes through [record] and only
     appends to the active collector. The tables are updated outside capture. *)
  let record delivery =
    match !collectors with
    | effects :: _ -> effects := delivery :: !effects
    | [] -> apply delivery

  let case_dependency owner indname =
    if owner <> "" then record (Case_dependency(owner, indname))

  (* The declaration being translated owns the lambda lifts [names]. *)
  let own_lambdas names =
    if names <> [] && !translation_owner <> "" then
      record (Lambda_owner(names, !translation_owner))

  let capture make =
    let effects = ref [] in
    let result = Hhlib.with_ref collectors (effects :: !collectors) make in
    (result, List.rev !effects)

  let commit effects = List.iter record effects
end

(* Delivers the structural theory of [dependencies] to the declaration being
   translated and to the lift being built around it, if any. *)
let deliver_dependencies dependencies =
  List.iter
    (fun dependency ->
       Translation_effects.case_dependency !translation_owner dependency;
       Lift_dependencies.record dependency)
    dependencies

(* [make ()] with the dependencies it delivers, collected rather than passed
   on. *)
let collecting_dependencies make =
  let dependencies = ref [] in
  let collectors = Lift_dependencies.collectors in
  let result = Hhlib.with_ref collectors (dependencies :: !collectors) make in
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
  let (result, dependencies) =
    collecting_dependencies make
  in
  let reused =
    match reuses_lift with
    | Some flag -> !flag
    | None -> false
  in
  let delivered =
    match flatten_app (fst result) with
    | Const name, _
         when Atp_names.is_generated_name name ->
       if reused then
         Hhlib.sort_uniq String.compare
           (dependencies @ Lift_dependencies.find name)
       else begin
         if dependencies <> [] then
           Lift_dependencies.add name dependencies;
         Lift_dependencies.find name
       end
    | _ -> Hhlib.sort_uniq String.compare dependencies
  in
  deliver_dependencies delivered;
  result

(******************************************************************************)
(* Translation on trial *)

(* A translation made on trial: a schema application whose translated arity
   decides whether it may be used, the type of a membership atom
   ([Transl_terms.tentatively]), a local fact with the templates of the
   families it reaches, a typing formula read for a local fact, or a child
   of a cover.  [speculate_translation make] runs [make] holding back its
   structural dependencies and its ownership and case-dependency
   effects; [commit_speculation] delivers them (to the enclosing speculation,
   if any) and [discard_speculation] drops them with the result.  What the
   discarded translation added to the translation caches stays, since it
   describes the symbols themselves, except what [Hashing.tentative_lifts]
   retracts and the lifts [Hashing.without_registrations] does not
   register. *)
type speculation = {
  spec_dependencies : string list;
  spec_effects : Translation_effects.delivery list;
}

let speculate_translation make =
  let ((result, effects), dependencies) =
    collecting_dependencies (fun () -> Translation_effects.capture make)
  in
  (result,
   { spec_dependencies = Hhlib.sort_uniq String.compare dependencies;
     spec_effects = effects })

let discarded_speculations = ref 0
let discarded_speculation_effects = ref 0

let discard_speculation speculation =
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

(* [make ()] on trial, with a function that settles the trial: given [true]
   it commits the structural effects of [make] ([commit_speculation]); given
   [false] it discards them ([discard_speculation]) and retracts the lifts
   and cache entries [make] added ([Hashing.tentative_lifts]). *)
let trial make =
  let ((result, retract), speculation) =
    speculate_translation (fun () -> Hashing.tentative_lifts make)
  in
  (result,
   fun keep ->
     if keep then commit_speculation speculation
     else begin
       discard_speculation speculation;
       retract ()
     end)

(******************************************************************************)
(* Replaying cached translations *)

(* A translation just built, as a cache keeps it.  Its side axioms are a
   difference list; leaving that composition unevaluated retains a shared
   expression DAG, which repeated instance reuse can expand many times when
   the enclosing declaration is finally extracted.  So the axioms are composed
   and validated here, once, and with them the lambda lifts are listed that
   they define, also those of the bundles nested in this one.  [constants] are
   the constants of the value: a lambda among them may have no axiom, as one
   whose body is a match with no branch. *)
let freeze constants (value, mk) =
  let axioms = compose_axioms [mk []] in
  { (* [axioms @ []] is [axioms], so serving the empty tail without copying
       lets [extract_axioms] read a cached bundle in constant time. *)
    ct_translation =
      (value, fun tail -> if tail == [] then axioms else axioms @ tail);
    ct_lambdas =
      Hhlib.sort_uniq String.compare
        (List.filter_map Atp_names.lambda_symbol
           (constants @ List.map fst axioms)) }

(* The translation [entry] of a cache.  Its axioms join those of the
   declaration being translated, which therefore owns the lambda lifts they
   define; otherwise a later instance of one of them would mint a duplicate
   symbol and a link equation. *)
let replay entry =
  Translation_effects.own_lambdas entry.ct_lambdas;
  entry.ct_translation

(* Caches [lift], built over [Hashing.key_context key], under [key] and
   returns it with its axioms composed. *)
let insert_lift name key lift =
  let entry = freeze (get_const_names (fst lift)) lift in
  Hashing.insert_key name coqterm_hash key entry;
  entry.ct_translation

(* [lift], built over [Hashing.key_context key], in the context that [key] was
   made in. *)
let rename_lift key (tm, axioms) = (Hashing.rename_key key tm, axioms)

(* The lift cached under [name] and [key], built by [make] from the canonical
   context and term where there is none. *)
let find_or_insert_lift name key make =
  rename_lift key
    (match Hashing.find_key name coqterm_hash key with
     | Some entry -> replay entry
     | None ->
        insert_lift name key
          (make (Hashing.key_context key) (Hashing.key_term key)))

(* The lift of the case [tm] in [ctx] under its
   [Transl_terms.case_occurrence_key] [key], built by [make] where it is not
   cached; under a key of its occurrence, its symbol is recorded unshared. *)
let find_or_insert_case key ctx tm make =
  let lift = find_or_insert_lift key (Hashing.canonical_key ctx tm) make in
  begin match flatten_app (fst lift) with
  | Const name, _ when key <> "" -> record_unshared name
  | _ -> ()
  end;
  lift

(* The value of [name] in [table], built by [make ()] on a miss and
   refreshed by [refresh] on a hit.  Every use adds the axioms and delivers
   the dependencies and the lift ownership of the translation, as a cached
   lift does. *)
let cached table refresh name make =
  match Hashtbl.find_opt table name with
  | Some (entry, dependencies) ->
     deliver_dependencies dependencies;
     let (value, axioms) = replay entry in
     (refresh value, axioms)
  | None ->
     let (entry, dependencies) =
       collecting_dependencies (fun () -> freeze [] (make ()))
     in
     let dependencies = Hhlib.sort_uniq String.compare dependencies in
     Hashing.bind_tentatively table name (entry, dependencies);
     deliver_dependencies dependencies;
     entry.ct_translation

let clear_problem () =
  discarded_speculations := 0;
  discarded_speculation_effects := 0;
  Case_dependencies.clear ();
  Lift_dependencies.clear ();
  Lift_owners.clear ();
  translation_owner := "";
  Hashtbl.clear unshared_symbols;
  Hashing.clear coqterm_hash
