(* The axioms monad and the state of a translation: the cache of the lifts,
   the structural theory and the lifts each declaration has available. *)

open Coqterms

(* A value with the function that prepends its axioms to a list. *)
type 'a axioms_monad = 'a * (fol_axioms -> fol_axioms)

val return : 'a -> 'a axioms_monad
val (>>=) : 'a axioms_monad -> ('a -> 'b axioms_monad) -> 'b axioms_monad
val (>>) : 'a axioms_monad -> 'b axioms_monad -> 'b axioms_monad

(* [f] over the list, left to right *)
val mapM : ('a -> 'b axioms_monad) -> 'a list -> 'b list axioms_monad

(* [f] on each element of the list, left to right, for its axioms *)
val iterM : ('a -> unit axioms_monad) -> 'a list -> unit axioms_monad

(* The element at a position of a list of translations, with the axioms of
   all of them. *)
val listM_nth : 'a axioms_monad list -> int -> 'a axioms_monad
val add_axiom : string * fol -> unit axioms_monad
val extract_axioms : 'a axioms_monad -> fol_axioms

(* [substvar] for each binding in turn whose variable occurs in the term *)
val subst_occurring : (string * coqterm) list -> coqterm -> coqterm

(* A translation as the caches keep it, with the lambda lifts it defines. *)
type 'a cached_translation

(* The cached translations of terms, up to the names of variables. *)
val coqterm_hash : coqterm cached_translation Hashing.coqterms_hash

(* The declaration being translated, [""] outside one. *)
val translation_owner : string ref

(* The number of erased proof-case occurrences met in the declaration being
   translated; [Coq_transl.translate] resets it. *)
val proof_case_counter : int ref
val fresh_proof_case_key : unit -> string

(* Whether an erased well-founded recursion was met in the declaration being
   translated, whose equations must then keep their proof premises;
   [Coq_transl.translate] resets it. *)
val wf_mark : bool ref

(* By declaration, the inductives and the membership definitions whose axioms
   its own have to come with. *)
module Case_dependencies : sig
  val add : string (* owner *) -> string -> unit
  val find : string (* owner *) -> string list
  val remove : string (* owner *) -> unit
end

(* By declaration, the lambda lifts it has available. *)
module Lift_owners : sig
  val mem : string (* symbol *) -> string (* owner *) -> bool
  val remove : string (* owner *) -> unit
end

(* By lift symbol, the dependencies that every use of it delivers; [record]
   adds one to those of the lift being built. *)
module Lift_dependencies : sig
  val record : string -> unit
  val find : string (* symbol *) -> string list
end

(* Makes the given lambda lifts available to the declaration being
   translated. *)
val own_lambdas : string list -> unit

(* Delivers the given structural dependencies to the declaration being
   translated and to the lift being built around it, if any. *)
val deliver_dependencies : string list -> unit

(* [with_lift_dependencies ~reuse build] is the lift [build ()] with its
   dependencies recorded for its symbol and delivered, unless [reuse ()] gives
   a lift whose symbol was registered before: its dependencies are delivered
   and not recorded. *)
val with_lift_dependencies : ?reuse:(unit -> coqterm axioms_monad option) ->
  (unit -> coqterm axioms_monad) -> coqterm axioms_monad

(* [build ()] with the dependencies it delivers, collected rather than passed
   on to the lift being built. *)
val collecting_dependencies : (unit -> 'a) -> 'a * string list

(* The translation of an entry of a cache, whose lambda lifts it makes
   available to the declaration being translated. *)
val replay : 'a cached_translation -> 'a axioms_monad

(* [insert_lift name key lift] caches [lift], built over
   [Hashing.key_context key], and returns it with its axioms composed. *)
val insert_lift : string -> Hashing.canonical_key -> coqterm axioms_monad ->
  coqterm axioms_monad

(* A lift built over [Hashing.key_context key], in the context that the key
   was made in. *)
val rename_lift : Hashing.canonical_key -> coqterm axioms_monad ->
  coqterm axioms_monad

(* The lift cached under a name and a key, built from the canonical context
   and term where there is none, in the context that the key was made in. *)
val find_or_insert_lift : string -> Hashing.canonical_key ->
  (coqcontext -> coqterm -> coqterm axioms_monad) -> coqterm axioms_monad

(* Clears the tables, the cache of the lifts and the statistics. *)
val clear_problem : unit -> unit
