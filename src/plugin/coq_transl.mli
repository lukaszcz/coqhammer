(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

val reinit : hhdef list -> unit

val translate : string (* name *) -> fol_axioms (* axioms *)

val retranslate : string list (* names *) -> unit
val get_axioms : string list (* definition names *) -> fol_axioms
val remove_def : string (* name *) -> unit
val cleanup : unit -> unit

(* [begin_problem defs hyps] clears all translation state ([cleanup]), then
   calls [reinit_problem defs hyps]. *)
val begin_problem : hhdef list -> string list -> unit

(* [reinit_problem defs hyps] adds the declarations [defs] ([reinit]) and
   registers the hypotheses [hyps], given innermost first, as those whose
   translations may state local facts.  It keeps the caches that [reinit]
   keeps. *)
val reinit_problem : hhdef list -> string list -> unit

(* [output_problem_axioms fmt oc name axioms] writes the problem of the
   conjecture [name] given its axioms with those of its premises
   ([get_axioms]). *)
val output_problem_axioms : Tptp_out.format -> out_channel ->
  string (* conjecture name *) -> fol_axioms -> unit

(* [write_problem] writes the problem to each file, in the format paired with
   it *)
val write_problem : (Tptp_out.format * string (* file name *)) list ->
  string (* conjecture name *) ->
  string list (* dependency names *) -> unit
