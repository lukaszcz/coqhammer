(* An extensionality limit.  total identifies the predicate marked, whose
   only constructor is at One.k, with the constant predicate True through
   functional and propositional extensionality; One.t is sealed, so the
   problem does not know that One.k is its only element.  Without the guard
   of its index, the inverse of marked holds at every object, and every
   object equals One.k, the truth values included.
   check-omission-limits.sh dumps a false goal over these definitions with
   Hammer InversionGuardOmission off and on, and asks the ATPs to refute the
   axioms of each problem alone.  It is a documented limit of the omission,
   not a regression: with the switch on those axioms are contradictory. *)

From Hammer Require Import Hammer.
From Stdlib Require Import FunctionalExtensionality PropExtensionality.
Module Type ONE.
  Parameter t : Set.
  Parameter k : t.
  Parameter unique : forall x : t, x = k.
End ONE.
Module One : ONE.
  Definition t := unit.
  Definition k := tt.
  Lemma unique : forall x : t, x = k.
  Proof. intros []; reflexivity. Qed.
End One.
Unset Elimination Schemes.
Inductive marked : One.t -> Prop := hit : marked One.k.
Lemma total : marked = (fun _ : One.t => True).
Proof.
  apply functional_extensionality; intro x; apply propositional_extensionality.
  rewrite (One.unique x); split; constructor.
Qed.
Print Assumptions total.

Set Hammer Predictions 1.

Goal marked = marked -> True = False.
Proof.
  intros h.
  Unset Hammer InversionGuardOmission.
  hammer_dump "omission_limit_ext-off.p".
  Set Hammer InversionGuardOmission.
  hammer_dump "omission_limit_ext-on.p".
Abort.

Lemma refute_goal : ~ (marked = marked -> True = False).
Proof. intro h; specialize (h eq_refl); rewrite <- h; exact I. Qed.
