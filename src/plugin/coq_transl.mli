(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

(* The name of the declaration of the goal.  With Hammer MembershipBridge,
   its binders keep the guards they have without it, which the negated
   conjecture asserts, however many alternatives they have. *)
val conjecture_name : string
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
val speculation_stats : unit -> int * int
val output_problem : out_channel -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
val write_problem : string (* file name *) -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
