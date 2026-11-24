(* fake-env: FAKE_VAMPIRE_OUTPUT=cores/g05-vampire.contradictory.out *)
(* fake-env: FAKE_EPROVER_OUTPUT=cores/g05-eprover.contradictory.out *)
(* The captured refutations of the axioms alone for g05, each prover
   alone: a status of ContradictoryAxioms is accepted, and the goal closes
   because the reconstructed proof checks. *)

Require Import fake_provers.

Set Hammer Vampire.
Lemma vampire_contradictory : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin vampire_contradictory".
  intros x.
  hammer.
Qed.
Unset Hammer Vampire.

Set Hammer Eprover.
Lemma eprover_contradictory : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin eprover_contradictory".
  intros x.
  hammer.
Qed.
