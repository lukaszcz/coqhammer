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

(* [begin_problem defs hyps] begins the translation state of a problem
   whose declarations are [defs] and whose goal has the hypotheses named
   [hyps], innermost first, as [Hammer_main] gives them: everything of an
   earlier translation cleared ([cleanup]), then [reinit_problem]. *)
val begin_problem : hhdef list -> string list -> unit

(* [reinit_problem defs hyps] adds the declarations [defs] ([reinit]) and
   registers the hypotheses named [hyps], given innermost first, in the
   order of the context, outermost first, whose translations may state
   local facts (Hammer LocalFacts), keeping
   the caches that [reinit] keeps.  [Hammer_transl] begins its translation
   so, after removing the goal and the hypotheses ([remove_def]) instead of
   clearing everything, so that its caches persist across calls. *)
val reinit_problem : hhdef list -> string list -> unit
val speculation_stats : unit -> int * int
val output_problem : out_channel -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
val write_problem : string (* file name *) -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
