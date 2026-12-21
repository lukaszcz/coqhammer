(* Proofview.tclTIMEOUT is incorrect because of a bug in OCaml
   runtime. This file contains a timeout implementation based on
   Unix.fork. See:

   https://caml.inria.fr/mantis/view.php?id=7709
   https://caml.inria.fr/mantis/view.php?id=4127
   https://github.com/coq/coq/issues/7430
   https://github.com/coq/coq/issues/7408

*)

open Hammer_lib

(* ptimeout implements timeout by running the tactic in a forked worker first *)
let ptimeout n tac = Hhpartac.partac n [tac] (fun _ tac -> tac)
