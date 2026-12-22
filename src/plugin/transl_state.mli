(* The axioms monad and the state of a translation: the cache of the lifts,
   the structural theory and the lifts each declaration has available, and
   translations made on trial. *)

open Coqterms

(* Raises the error of a broken invariant of the translation. *)
val internal_error : string -> 'a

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

(* The cached translations of terms, up to the names of variables. *)
val coqterm_hash : coqterm axioms_monad Hashing.coqterms_hash

(* The declaration being translated, [""] outside one. *)
val translation_owner : string ref

(* The given lift symbol, recorded as one that the lifted term does not
   determine. *)
val unshared_lift : string -> string

(* [converted_apart tm tm1]: whether [tm1], converted from [tm], may differ at
   another conversion of [tm]. *)
val converted_apart : coqterm -> coqterm -> bool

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

(* By declaration, the lift symbols that its axioms define. *)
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

(* Additions to [Case_dependencies] and [Lift_owners], held back while a
   translation is on trial. *)
module Translation_effects : sig
  type delivery
  val case_dependency : string (* owner *) -> string -> unit
  val lift_owner : string (* symbol *) -> string (* owner *) -> unit
end

(* [with_lift_dependencies ~reuses_lift make] is [make ()], a lift, with its
   dependencies recorded for its symbol and delivered.  [make] sets
   [reuses_lift] when the symbol was registered before; the dependencies are
   then delivered and not recorded. *)
val with_lift_dependencies : ?reuses_lift:bool ref ->
  (unit -> coqterm axioms_monad) -> coqterm axioms_monad

(* The dependencies and the effects that a translation held back. *)
type speculation = {
  spec_dependencies : string list;
  spec_effects : Translation_effects.delivery list;
}

(* [make ()] with its dependencies and effects held back, for
   [commit_speculation] to deliver or [discard_speculation] to drop. *)
val speculate_translation : (unit -> 'a) -> 'a * speculation
val discard_speculation : speculation -> unit

(* The number of discarded speculations that had dependencies or effects, and
   of those. *)
val speculation_stats : unit -> int * int
val commit_speculation : speculation -> unit

(* [make ()] on trial, with a function that settles the trial: given [true]
   it delivers what [make] held back; given [false] it drops that and retracts
   the lifts and cache entries [make] added. *)
val trial : (unit -> 'a) -> 'a * (bool -> unit)

(* Gives the declaration being translated the lifts that the axioms of a
   replayed translation define. *)
val record_bundle_owners : 'a axioms_monad -> unit

(* [find_or_insert_case key ctx tm make]: the lift of the case [tm] in [ctx]
   under the key of its occurrence, built by [make] where it is not cached. *)
val find_or_insert_case : string -> coqcontext -> coqterm ->
  (coqcontext -> coqterm -> coqterm axioms_monad) -> coqterm axioms_monad

(* [cached table refresh name make]: the value of [name] in [table], with its
   axioms and dependencies, built by [make ()] on a miss and refreshed by
   [refresh] on a hit. *)
val cached :
  (string, 'a * (fol_axioms -> fol_axioms) * string list) Hashtbl.t ->
  ('a -> 'a) -> string -> (unit -> 'a axioms_monad) -> 'a axioms_monad

(* Clears the tables, the cache of the lifts and the statistics. *)
val clear_problem : unit -> unit
