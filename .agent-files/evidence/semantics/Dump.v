From Hammer Require Import Hammer.
Require Import Sem.
Set Hammer Predictions 1.
Goal marked = marked -> True = False.
Proof. intros h. hammer_dump "base.p". Abort.
Lemma refute_goal : ~ (marked = marked -> True = False).
Proof. intro h; specialize (h eq_refl); rewrite <- h; exact I. Qed.
