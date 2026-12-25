(* The settings of the tests with fake provers: run-fake-provers.sh puts
   fake-prover first on PATH as vampire, eprover and cvc5, and each prover
   call of a test prints the next file of its "fake-output" lines, in order.
   The script then checks the messages and the prover command lines.  Every
   prover is off and each test turns on the ones it needs; SAutoLimit 0 sends
   every goal to the provers, GSMode 0 makes one call per hammer, and
   minimization is off except where tested. *)
From Hammer Require Export Hammer.
From Stdlib Require Export Arith.PeanoNat.
Require Export spec_defs.

#[export] Set Hammer SAutoLimit 0.
#[export] Set Hammer GSMode 0.
#[export] Set Hammer ReconstrRetries 0.
#[export] Set Hammer Predictions 128.
#[export] Set Hammer MinimizationThreshold 1000.
#[export] Unset Hammer Vampire.
#[export] Unset Hammer Eprover.
#[export] Unset Hammer Z3.
#[export] Unset Hammer CVC5.
