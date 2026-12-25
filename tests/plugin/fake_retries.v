(* hammer with fake provers (fake_setup.v): the retries, the order of the
   reconstruction batches and an interrupt. *)
Require Import fake_setup.

Set Hammer CVC5.

(* A failed reconstruction is followed by another ATP proof only when
   ReconstrRetries allows it. *)
Set Hammer GSMode 1.
(* fake-output: cores/vec-inverse.out *)
Lemma no_retry : forall n, packet n -> P n.
Proof. intros n h. idtac "begin no_retry". Fail hammer. Abort.
Set Hammer ReconstrRetries 1.
(* fake-output: cores/vec-inverse.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma retry : forall n, packet n -> P n.
Proof. intros n h. idtac "begin retry". hammer. Qed.

(* An ATP proof equal to one already tried is skipped without using up a
   retry. *)
(* fake-output: cores/vec-inverse.out *)
(* fake-output: cores/vec-inverse.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma retry_skips_repeated : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.

(* So is one that minimization turns into a proof already tried. *)
Unset Hammer CVC5.
Set Hammer Vampire.
Set Hammer MinimizationThreshold 1.
(* fake-output: cores/g05-vampire.contradictory-small.out *)
(* fake-output: cores/g05-vampire.padded.out *)
(* fake-output: cores/g05-vampire.contradictory-small.out *)
(* fake-output: cores/g01-vampire.out *)
Lemma retry_skips_minimized : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.
Set Hammer MinimizationThreshold 1000.
Unset Hammer Vampire.
Set Hammer CVC5.

(* When the retry finds no ATP proof, the failure reported is that of the
   reconstruction. *)
(* fake-output: cores/vec-inverse.out *)
(* fake-output: cores/g05-eprover.timeout.out *)
Lemma retry_unproved : forall n, packet n -> P n.
Proof. intros n h. idtac "begin unproved". Fail hammer. Abort.

Parameter step : nat -> nat -> nat -> Prop.
Axiom step1 : forall x y z, step x y z -> step y (S x) z.
Axiom step2 : forall x y z, step (S x) y z -> step x z (S y).
Axiom step3 : forall x y z, step x (S y) z -> step z y x.
Set Hammer GSMode 2.

(* The second proof is reconstructed before the later batches are tried on the
   first, which keeps the tactics busy until the second has arrived. *)
(* fake-output: cores/step-packet.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma first_batch_on_each : forall n, packet n -> step 0 1 2 -> P n.
Proof. intros n h h0. idtac "begin first_batch_on_each". hammer. Qed.

(* An interrupt of the reconstruction stops the prover still running: the
   first proof keeps the reconstruction tactics busy.  This is the last call,
   since the next would stop the prover too. *)
(* fake-output: cores/step.out *)
(* fake-output: hang *)
Lemma interrupted : step 0 1 2 -> step 100 200 301.
Proof. intros h. Fail Timeout 5 hammer. Abort.
