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
