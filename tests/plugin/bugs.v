From Hammer Require Import Hammer.

Hammer_version.
Hammer_objects.

Section Bug01.

Variable P R : nat -> Prop.
Variable Q : nat -> nat -> Prop.

Axiom R_implies_P : forall x,
  R x ->
  P x.

Axiom P_Q_trans : forall x y,
  P x ->
  Q x y ->
  P y.

Lemma bug01 : R 0 -> Q 0 1 -> P 1.
Proof.
  hammer.
Qed.

End Bug01.

From Stdlib Require Import StrictProp.

Fixpoint s_eq_nat (n m : nat) : SProp :=
  match n with
  | O => match m with O => sUnit | _ => sEmpty end
  | S n' => match m with O => sEmpty | S m' => s_eq_nat n' m' end
  end.

(* The original #156 example. On old Rocq this raised a kernel anomaly
   ("kernel/inductive.ml ... Assertion failed"). It is fixed upstream on Rocq
   9.1; hammer now fails gracefully -- the ATPs cannot prove it because the
   SProp-recursive s_eq_nat is translated proof-irrelevantly (its computational
   content is lost), which is a completeness limitation, not a crash. We only
   assert the absence of an anomaly: a real kernel anomaly is a critical
   exception that "try" cannot swallow, so it would fail this file. *)
Goal forall n m, s_eq_nat n m -> n = m.
Proof. intros n m. try hammer. Abort.
