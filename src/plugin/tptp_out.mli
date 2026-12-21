open Coqterms

type format = Tptp | Smtlib

(* the file name extension of a format, and the format of a file name: SMT-LIB
   for ".smt2", TPTP otherwise *)
val extension : format -> string
val format_of_file : string -> format

(* write an already translated problem to FOF TPTP or to SMT-LIB format *)
val write_fol_problem : format -> (string -> unit) (* output function *) ->
  fol_axioms (* axioms *) -> (string (* name *) * fol (* formula *)) (* goal *) ->
  unit
