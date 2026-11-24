(* fake-env: FAKE_VAMPIRE_OUTPUT=cores/g01-vampire.out *)
(* fake-env: FAKE_EPROVER_OUTPUT=cores/g01-eprover.out *)
(* The captured Theorem proofs of g01, each prover alone. *)

Require Import fake_provers.

Set Hammer Vampire.
Lemma vampire_theorem : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "fake_provers: begin vampire_theorem".
  intros n h.
  hammer.
Qed.
Unset Hammer Vampire.

Set Hammer Eprover.
Lemma eprover_theorem : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "fake_provers: begin eprover_theorem".
  intros n h.
  hammer.
Qed.
