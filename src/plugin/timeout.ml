(* Proofview.tclTIMEOUT is incorrect because of a bug in OCaml
   runtime. This file contains a timeout implementation based on
   Unix.fork. See:

   https://caml.inria.fr/mantis/view.php?id=7709
   https://caml.inria.fr/mantis/view.php?id=4127
   https://github.com/coq/coq/issues/7430
   https://github.com/coq/coq/issues/7408

*)

open Hammer_lib

(* ptimeout implements timeout by running the tactic in a forked worker first.
   A limit of 0 is an expired one, which [partac] would take as no limit. *)
let ptimeout n tac =
  if n <= 0 then
    Proofview.tclZERO Logic_monad.Tac_Timeout
  else
    Hhpartac.partac n [tac] (fun _ tac -> tac)
