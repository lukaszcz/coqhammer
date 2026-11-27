(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

(* The name of the declaration of the goal, the conjecture of a problem.  Its
   statement keeps the expanded guards of its binders, which the negated
   conjecture asserts, whatever the product of their alternatives. *)
val conjecture_name : string
val reinit : hhdef list -> unit
val translate : string (* name *) -> fol_axioms (* axioms *)
val retranslate : string list (* names *) -> unit
val get_axioms : string list (* definition names *) -> fol_axioms
val remove_def : string (* name *) -> unit
val cleanup : unit -> unit
val speculation_stats : unit -> int * int
(* The siblings that [Coq_erasure.read_constructor] binds the other
   components of a fixpoint block to: those the translation names the
   components by with Hammer MutualFixpoints set, none with it unset. *)
val index_siblings : Coq_erasure.fixpoint_siblings
(* The owners of every axiom of the problem [write_problem] writes for the
   same names, the conjecture included: the declarations (the conjecture,
   the dependencies and their structural declarations) whose translated
   bundles hold the axiom.  An axiom in several bundles has all their owners.
   The fixed background axioms of every translation are in no bundle and
   have no owner.  The axioms come sorted by name and each owner list is
   sorted and without duplicates, both by [String.compare].  The axioms the
   TPTP writer adds itself (see [output_problem]) are not among them. *)
val problem_provenance : string (* conjecture name *) ->
  string list (* dependency names *) -> (string * string list) list
(* Writes the problem through the output function; returns the names of the
   axioms the TPTP writer adds itself (Tptp_out.write_fol_problem). *)
val output_problem : (string -> unit) (* output function *) ->
  string (* conjecture name *) -> string list (* dependency names *) ->
  string list
val write_problem : string (* file name *) -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
