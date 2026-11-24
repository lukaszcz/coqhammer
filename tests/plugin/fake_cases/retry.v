(* fake-env: FAKE_CVC4_OUTPUT=cores/vec-inverse.out *)
(* fake-env: FAKE_CVC4_OUTPUT_2=cores/g01-cvc4.out *)
(* A failed reconstruction followed by another ATP proof.  Under GSMode 1
   the greedy schedule runs one prover call at a time; with CVC4 alone
   enabled, a round runs the first CVC4 entry of the schedule not yet tried.
   The first call answers with a core that cannot reconstruct g01: the
   inverse of vec only, so h is cleared and P n is left without it, which
   every batch fails on at once.  ReconstrRetries 1 allows one more round,
   whose call answers with the real CVC4 capture for g01, from which the
   goal is reconstructed. *)

Require Import fake_provers.

Set Hammer CVC4.
Set Hammer GSMode 1.
Set Hammer ReconstrRetries 1.

Lemma retry : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "fake_provers: begin retry".
  intros n h.
  hammer.
Qed.
