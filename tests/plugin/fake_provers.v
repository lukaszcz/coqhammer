(* hammer with fake provers (fake_setup.v): the answers of Vampire and
   Eprover, minimization and the local facts. *)
From Hammer Require Import Hammer.

(* Unset sets a number back to its default. *)
Test Hammer Predictions. Test Hammer ATPLimit. Test Hammer ReconstrLimit.
Test Hammer MinimizationThreshold. Test Hammer GSMode.
Unset Hammer Predictions. Unset Hammer ATPLimit. Unset Hammer ReconstrLimit.
Unset Hammer MinimizationThreshold. Unset Hammer GSMode.
Test Hammer Predictions. Test Hammer ATPLimit. Test Hammer ReconstrLimit.
Test Hammer MinimizationThreshold. Test Hammer GSMode.

Require Import fake_setup.

Set Hammer Vampire.
(* fake-output: cores/g01-vampire.out *)
Lemma theorem : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.

(* Without OwnerRetention, h is cleared before reconstruction although the
   proof uses its typing axiom. *)
(* fake-output: cores/g01-vampire.out *)
Unset Hammer OwnerRetention.
Lemma unretained : forall n, packet n -> P n.
Proof. intros n h. Fail hammer. Abort.
Set Hammer OwnerRetention.

(* fake-output: cores/g05-vampire.contradictory.out *)
Lemma vampire_contradictory : forall x : fin 0, False.
Proof. intros x. hammer. Qed.

(* An answer that cannot be read is reported also by a prover in a child. *)
(* fake-output: cores/g01-vampire.unreadable.out *)
(* fake-output: cores/g01-vampire.unreadable.out *)
Lemma unreadable_answer : forall n, packet n -> P n.
Proof. intros n h. Fail hammer. Unset Hammer Parallel. Fail hammer. Abort.
Set Hammer Parallel.

(* Minimization reruns the prover on the premises of the core: an answer with
   fewer premises replaces the core, a timeout keeps it. *)
Set Hammer MinimizationThreshold 1.
(* fake-output: cores/g05-vampire.padded.out *)
(* fake-output: cores/g05-vampire.contradictory-small.out *)
Lemma minimize_accepted : forall x : fin 0, False.
Proof. intros x. idtac "begin minimize_accepted". hammer. Qed.
(* fake-output: cores/g05-vampire.padded.out *)
(* fake-output: cores/g05-vampire.timeout.out *)
Lemma minimize_fallback : forall x : fin 0, False.
Proof. intros x. idtac "begin minimize_fallback". hammer. Qed.
Set Hammer MinimizationThreshold 1000.
Unset Hammer Vampire.

Set Hammer Eprover.
(* fake-output: cores/g05-eprover.contradictory.out *)
Lemma eprover_contradictory : forall x : fin 0, False.
Proof. intros x. hammer. Qed.

(* fake-output: cores/g05-eprover.timeout.out *)
Lemma eprover_timeout : forall x : fin 0, False.
Proof. intros x. Fail hammer. Abort.
(* fake-output: cores/g05-eprover.gaveup.out *)
Lemma eprover_gaveup : forall x : fin 0, False.
Proof. intros x. Fail hammer. Abort.

(* A proof from the local fact of h alone. *)
(* fake-output: cores/hinv.out *)
Lemma local_fact : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.

(* The fact of y used the equality e, which reconstruction keeps. *)
Definition fin_tag {k} (y : fin k) : nat :=
  match y with F1 n => n | FS n _ => n end.
(* fake-output: cores/hinv-eq.out *)
Lemma local_fact_equality : forall k m (e : k = S m) (y : fin k), fin_tag y = m.
Proof. intros k m e y. hammer. Qed.

(* The fact of h, at evn, is proved by inverting the sibling oddn too. *)
Inductive evn : nat -> Prop :=
| evn0 : evn 0
| evnS : forall n, oddn n -> evn (S n)
with oddn : nat -> Prop :=
| oddnS : forall n, evn n -> oddn (S n).
(* fake-output: cores/hinv-mutual.out *)
Lemma local_fact_mutual : forall n (h : evn (S (S n))), evn n.
Proof. intros n h. hammer. Qed.
