(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

val reinit : hhdef list -> unit
val translate : string (* name *) -> fol_axioms (* axioms *)
val retranslate : string list (* names *) -> unit
val get_axioms : string list (* definition names *) -> fol_axioms
val remove_def : string (* name *) -> unit
val cleanup : unit -> unit
val speculation_stats : unit -> int * int
val output_problem : Tptp_out.format -> out_channel -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
(* [write_problem] writes the problem to each file, in the format paired with
   it *)
val write_problem : (Tptp_out.format * string (* file name *)) list ->
  string (* conjecture name *) ->
  string list (* dependency names *) -> unit
