(* The local facts: what the hypotheses of the goal's context state of
   themselves, by the inverses of their families at the given indices. *)

open Coqterms
open Transl_state

(* Makes the names, outermost first, the hypotheses of the goal's context
   whose translations may state local facts. *)
val set_local_hypotheses : string list -> unit

val is_local_hypothesis : string -> bool

(* The local fact of a hypothesis of the given type, where it has one. *)
val add_local_fact : string -> coqterm -> unit axioms_monad

(* The bundles, each with its owner, without the local facts of the proof
   hypotheses that repeat the fact of an earlier one. *)
val without_repeated_facts : (string * fol_axioms) list ->
  (string * fol_axioms) list
