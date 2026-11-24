open Coqterms

(* write an already translated problem to FOF TPTP format; returns the names
   of the axioms the writer adds itself, in no particular order: the
   definitions of the arity variants ($adef_) and of the type predicates
   ($tdef_) of the symbols of the problem *)
val write_fol_problem : (string -> unit) (* output function *) ->
  fol_axioms (* axioms *) -> (string (* name *) * fol (* formula *)) (* goal *) ->
  string list

(* The name of a formula as a written problem spells it, between the quotes
   of the atom that names it, and as a prover's output quotes it. *)
val formula_name : string -> string
