(* fake-env: FAKE_VAMPIRE_OUTPUT=cores/g05-vampire.padded.out *)
(* fake-env: FAKE_VAMPIRE_OUTPUT_2=cores/g05-vampire.contradictory-small.out *)
(* An accepted minimization step replaces the whole record.  The proof
   search returns a Theorem core that also names two lemmas the proof does
   not need; minimization, triggered by any dependency, reruns Vampire on
   the problem of that core and gets a ContradictoryAxioms core without
   them, which it accepts as it has fewer dependencies.  Reconstruction
   receives that record alone. *)

Require Import fake_provers.

Set Hammer Vampire.
Set Hammer MinimizationThreshold 1.

Lemma minimize_accepted : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin minimize_accepted".
  intros x.
  hammer.
Qed.
