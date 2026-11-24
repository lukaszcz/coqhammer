(* fake-env: FAKE_VAMPIRE_OUTPUT=cores/g05-vampire.gaveup.out *)
(* fake-env: FAKE_EPROVER_OUTPUT=cores/g05-eprover.gaveup.out *)
(* The refutations of contradictory.v under the status GaveUp, with the
   identical proof records: the status gate refuses them, so hammer fails
   without attempting reconstruction. *)

Require Import fake_provers.

Set Hammer Vampire.
Lemma vampire_gaveup : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin vampire_gaveup".
  intros x.
  Fail hammer.
Abort.
Unset Hammer Vampire.

Set Hammer Eprover.
Lemma eprover_gaveup : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "fake_provers: begin eprover_gaveup".
  intros x.
  Fail hammer.
Abort.
