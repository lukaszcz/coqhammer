(* fake-env: FAKE_VAMPIRE_OUTPUT=cores/g05-vampire.padded.out *)
(* fake-env: FAKE_VAMPIRE_OUTPUT_2=cores/g05-vampire.timeout.out *)
(* A minimization step that finds nothing returns the record it started
   from intact: the first call is that of minimize_accepted.v, and the
   minimization call times out. *)

Require Import fake_provers.

Set Hammer Vampire.
Set Hammer MinimizationThreshold 1.

Lemma minimize_fallback : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin minimize_fallback".
  intros x.
  hammer.
Qed.
