(* What a problem states of its primitive literals, which have no declaration
   that could be selected as a premise. *)

open Coqterms

(* The facts about the literals in the axioms [local], of the goal and the
   hypotheses, and in the others: the values of the primitive operations at them
   and of the definitions with a primitive type, also where an axiom applies
   them to variables and is of use at literals; the values of other functions
   and the truth of defined predicates at what was computed so; the types of the
   literals, and that they differ.  An application with an argument that may be
   a proof or an element of a subset, or with such a value, gets no fact.  The
   size of the facts is linear in that of the axioms, of which [local] get room
   first. *)
val facts : local:fol_axioms -> fol_axioms -> fol_axioms

(* Forgets the literals and the values of the last problem. *)
val clear : unit -> unit
