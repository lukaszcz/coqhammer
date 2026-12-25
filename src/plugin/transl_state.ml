(* The axioms monad and the state of a translation: the cache of the lifts,
   the structural theory and the lifts each declaration has available. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts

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
      Hhlib.find_or_add table owner (fun () -> Hashtbl.create 16)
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
  let add name dependencies =
    let previous = find name in
    Hashtbl.replace table name
      (Hhlib.sort_uniq String.compare (dependencies @ previous))
end

(* Makes the lambda lifts [names] available to the declaration being
   translated. *)
let own_lambdas names =
  if names <> [] && !translation_owner <> "" then
    Lift_owners.add names !translation_owner

(* Delivers the structural theory of [dependencies] to the declaration being
   translated and to the lift being built around it, if any. *)
let deliver_dependencies dependencies =
  List.iter
    (fun dependency ->
       if !translation_owner <> "" then
         Case_dependencies.add !translation_owner dependency;
       Lift_dependencies.record dependency)
    dependencies

(* [build ()] with the dependencies it delivers, collected rather than passed
   on. *)
let collecting_dependencies build =
  let dependencies = ref [] in
  let collectors = Lift_dependencies.collectors in
  let result = Hhlib.with_ref collectors (dependencies :: !collectors) build in
  (result, !dependencies)

(* [reuse ()], if it is given and gives a value, and [build ()] otherwise.  The
   value of [reuse] reuses a lift symbol that is already registered -- a
   replayed cache entry, or a schema applied to a matching substitution --
   instead of minting one of its own.  The distinction decides who owns the
   structural theory collected while the lift was built.  When a lift is
   minted, those dependencies are properties of the lifted term itself and
   belong to the new symbol permanently.  When a symbol is reused they are
   properties of THIS occurrence only -- typically of converting the
   substitution arguments -- and attaching them to the shared symbol would
   deliver inversion and discrimination theory for inductives the symbol never
   inspects to every later user of it.  Either way the occurrence itself needs
   the union of the symbol's recorded theory and its own dependencies; in the
   minting case [add] followed by [find] computes exactly that union, so one
   expression serves both and only the [add] is suppressed on reuse. *)
let with_lift_dependencies ?(reuse = fun () -> None) build =
  let ((reused, result), dependencies) =
    collecting_dependencies (fun () ->
      match reuse () with
      | Some lift -> (true, lift)
      | None -> (false, build ()))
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
  own_lambdas entry.ct_lambdas;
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

(* The lift cached under [name] and [key], built by [build] from the canonical
   context and term where there is none. *)
let find_or_insert_lift name key build =
  rename_lift key
    (match Hashing.find_key name coqterm_hash key with
     | Some entry -> replay entry
     | None ->
        insert_lift name key
          (build (Hashing.key_context key) (Hashing.key_term key)))

let clear_problem () =
  Case_dependencies.clear ();
  Lift_dependencies.clear ();
  Lift_owners.clear ();
  translation_owner := "";
  Hashing.clear coqterm_hash
