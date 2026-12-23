(* hammer with fake provers: run-fake-provers.sh puts fake-prover first on
   PATH as vampire, eprover and cvc5, and each prover call prints the next
   file of the "fake-output" lines below, in order.  The script then checks
   the messages and the prover command lines.  Every prover is off and each
   lemma turns on the one it tests; SAutoLimit 0 sends every goal to the
   provers, GSMode 0 makes one call per hammer, and minimization is off
   except where tested. *)

From Hammer Require Import Hammer.
From Corelib Require Import PrimInt63.
From Stdlib Require Import Arith.PeanoNat.
Require Import spec_defs.

(* Unset sets a number back to its default. *)
Test Hammer Predictions. Test Hammer ATPLimit. Test Hammer ReconstrLimit.
Test Hammer MinimizationThreshold. Test Hammer GSMode.
Unset Hammer Predictions. Unset Hammer ATPLimit. Unset Hammer ReconstrLimit.
Unset Hammer MinimizationThreshold. Unset Hammer GSMode.
Test Hammer Predictions. Test Hammer ATPLimit. Test Hammer ReconstrLimit.
Test Hammer MinimizationThreshold. Test Hammer GSMode.

Set Hammer SAutoLimit 0.
Set Hammer GSMode 0.
Set Hammer ReconstrRetries 0.
Set Hammer Predictions 128.
Set Hammer MinimizationThreshold 1000.
Unset Hammer Vampire.
Unset Hammer Eprover.
Unset Hammer Z3.
Unset Hammer CVC5.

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
Unset Hammer Eprover.

Set Hammer CVC5.
(* The time limit of CVC5 is in milliseconds. *)
Set Hammer ATPLimit 3.
(* fake-output: cores/g01-cvc5.out *)
Lemma cvc5_limit : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.
Set Hammer ATPLimit 20.

(* The dep: on batch is tried early on a goal that may need it, and never
   introduces an axiom under AvoidUIP. *)
(* fake-output: cores/vec-inverse.out *)
Lemma dep_goal : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. idtac "begin dep_goal". hammer. Qed.
Set Hammer AvoidUIP.
(* fake-output: cores/vec-inverse.out *)
Lemma dep_goal_no_axiom : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. idtac "end dep_goal". Fail hammer. Abort.
Unset Hammer AvoidUIP.

(* Whether the goal may need the dep: on batch is found with a constructor
   without its parameter in an equation, and without computing the types of the
   premises, which would not end here. *)
(* fake-output: cores/g01-cvc5.out *)
Lemma dep_test : forall n (x : forall A, list A), packet n -> @nil = x -> P n.
Proof. intros n x h. hammer. Qed.
Definition slow (n : nat) : bool := Nat.eqb (Nat.pow 3 n) (S (Nat.pow 3 n)).
Set Hammer ReconstrLimit 1.
(* fake-output: cores/g01-cvc5.out *)
Lemma dep_test_slow : forall n, packet n -> (if slow 40 then True else False) -> P n.
Proof. intros n h. Timeout 30 Fail hammer. Abort.
Unset Hammer ReconstrLimit.

(* A hypothesis that cannot be read, here one with an array of a type declared
   without the operations of the library, is left out and reported.  A goal that
   cannot be read is an error, not a bug. *)
Primitive arr := #array_type.
Primitive mk : forall A, PrimInt63.int -> A -> arr A := #array_make.
Definition arr0 : arr nat := Eval compute in mk nat 1%uint63 0.
(* fake-output: cores/g01-cvc5.out *)
Lemma unreadable : forall n s, s = arr0 -> packet n -> P n /\ s = arr0.
Proof.
  unfold arr0. intros n s e h. split.
  - hammer.
  - Fail hammer. exact e.
Qed.

(* So is another goal that shares an existential variable, and both are reported
   once, not in each attempt. *)
(* fake-output: cores/g05-eprover.timeout.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_unreadable : forall (A : arr nat -> nat -> Prop) n, A arr0 n -> packet n ->
  exists m, (A arr0 m -> P m) /\ A arr0 m /\ m = n.
Proof.
  unfold arr0. intros A n h h0. eexists. split; [ intro u; hammer | auto ].
Qed.

(* A hypothesis with an existential variable of the goal is a premise of the
   goal, so it is not cleared before reconstruction although no core can list
   it. *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_hyp_kept : exists m, (packet m -> P m) /\ m = 0.
Proof.
  eexists. split.
  - intro e. hammer.
  - reflexivity.
Qed.

(* One whose existential variable is not in the goal is left out, so it neither
   gets a value that spoils the other goal nor disturbs reconstruction. *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_hyp_unlinked : forall n, packet n -> exists m, (m = n -> P n) /\ m = n.
Proof.
  intros n h. eexists. split.
  - intro e. idtac "begin evar_hyp_unlinked". hammer.
  - reflexivity.
Qed.

(* It is a premise in a second attempt. *)
(* fake-output: cores/g05-eprover.timeout.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_hyp_retry : exists m, (packet m -> exists k, P k) /\ m = 0.
Proof.
  eexists. split.
  - intro e. hammer.
  - reflexivity.
Qed.

(* Of the context of an existential variable, the unused proof u is cleared and
   the unused k, a possible value, is not. *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_context_cleared : forall n k, k = n -> packet n -> exists m, P m.
Proof. intros n k u h. eexists. idtac "begin evar_context_cleared". hammer. Qed.

(* The instance is one that the other goal allows, whichever of the two packets
   that is. *)
(* fake-output: cores/g01-cvc5.out *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_sibling : forall k n, packet k -> packet n ->
  (exists m, P m /\ m = k) /\ (exists m, P m /\ m = n).
Proof. intros k n h h0. split; eexists; split; [ hammer | reflexivity | hammer | reflexivity ]. Qed.

(* So is the one that sauto finds before the provers run, also when the other goal
   mentions it only in a local definition. *)
Set Hammer SAutoLimit 1.
Lemma evar_sibling_sauto : forall (A : nat -> Prop) k n, A k -> A n ->
  (exists m, A m /\ m = k) /\ (exists m, A m /\ m = n).
Proof.
  intros A k n h h0.
  split; evar (m : nat); exists m; split; [ hammer | reflexivity | hammer | reflexivity ].
Qed.

(* Or shares it only through a third goal, *)
Goal forall (A : nat -> Prop) k n, A k -> A n ->
  (exists m p, A m /\ m = p /\ p = k) /\ (exists m p, A m /\ m = p /\ p = n).
Proof.
  intros A k n h h0.
  split; do 2 eexists; (split; [| split ]); [ hammer | | | hammer | | ]; reflexivity.
Qed.
(* or with a hypothesis that is not linked to the goal. *)
Goal forall (R : nat -> nat -> Prop) T, (forall x, R x x -> T) -> R 1 1 ->
  exists m, (R m m -> T : Prop) /\ m = 5.
Proof. intros R T h h0. eexists. split. intro e. hammer. reflexivity. Qed.

(* A value is used also when a part of it is still open. *)
Goal forall (A B : nat * nat -> nat -> Prop) n, A (0, n) n -> (forall k, A (1, k) k) ->
  (forall k, B (1, k) k) -> exists k m, A m k /\ B m k.
Proof. intros A B n h h0 h1. eexists ?[k]. eexists. split. hammer. exact (h1 _). Abort.

(* The printed script sets the type of a value before the value. *)
Goal forall A : forall X, X -> Prop, A nat 0 -> exists X (x : X), A X x /\ X = nat.
Proof. intros A h. do 2 eexists. split. hammer. reflexivity. Qed.

(* The proof that sauto finds without an unprovable other goal is used: at once
   if it leaves the common value open, else after one round of the provers. *)
Goal exists m, m = m /\ m = S m.
Proof. eexists. split. hammer. Abort.
(* fake-output: cores/g05-eprover.timeout.out *)
Goal forall (A : nat -> Prop) n, A n -> exists m, A m /\ m = S m.
Proof. intros A n h. eexists. split. hammer. Abort.
(* That round has its time also when reconstruction has no limit. *)
Set Hammer ReconstrLimit 0.
(* fake-output: cores/gcd-comm-cvc5.out *)
Goal forall (A : nat -> Prop) k n, A n -> A k ->
  exists m, A m /\ m = n /\ Nat.gcd n k = Nat.gcd k n.
Proof. intros A k n h h0. eexists. split. hammer. exact (conj eq_refl (Nat.gcd_comm _ _)). Qed.
Unset Hammer ReconstrLimit.
Set Hammer SAutoLimit 0.

(* The goal is proved without the other one when they have no proof together. *)
(* fake-output: cores/g05-eprover.timeout.out *)
(* fake-output: cores/g01-cvc5.out *)
Goal forall n, packet n -> exists m, P m /\ m = S m.
Proof. intros n h. eexists. split. hammer. Abort.

(* fake-output: cores/g01-cvc5.out *)
Goal exists n, S n = n.
Proof. eexists. Fail hammer. Abort.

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
