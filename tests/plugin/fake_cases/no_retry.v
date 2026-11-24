(* fake-env: FAKE_CVC4_OUTPUT=cores/vec-inverse.out *)
(* fake-env: FAKE_CVC4_OUTPUT_2=cores/g01-cvc4.out *)
(* The settings and outputs of retry.v with ReconstrRetries 0: another ATP
   proof could be tried, but no retry is allowed, so the failed
   reconstruction from the first core makes hammer fail, after one prover
   call. *)

Require Import fake_provers.

Set Hammer CVC4.
Set Hammer GSMode 1.
Set Hammer ReconstrRetries 0.

Lemma no_retry : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "fake_provers: begin no_retry".
  intros n h.
  Fail hammer.
Abort.
