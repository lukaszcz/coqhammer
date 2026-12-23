(* What a problem states of its primitive literals, which have no declaration
   that could be selected as a premise. *)

open Coqterms

(* The facts about the literals in the given axioms: the values at them of the
   primitive operations and of the functions defined with these, also where an
   axiom applies them to variables and is of use at literals, the types of all
   these literals, and that they differ.  An operation with an argument that
   may be a proof or an element of a subset, or with such a value, gets no fact.
   The size of the facts is linear in that of the axioms, the first of which get
   room first. *)
val facts : fol_axioms -> fol_axioms
