(* fake-env: FAKE_CVC4_OUTPUT=cores/g01-cvc4.out *)
(* The command line of CVC4: its own time limit, --tlimit, is in
   milliseconds, and htimeout, the limit that is enforced, gets a second
   more than ATPLimit. *)

Require Import fake_provers.

Set Hammer CVC4.
Set Hammer ATPLimit 3.

Lemma cvc4_limit : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "fake_provers: begin cvc4_limit".
  intros n h.
  hammer.
Qed.
