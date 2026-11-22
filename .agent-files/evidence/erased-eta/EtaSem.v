From Hammer Require Import Hammer.

Module Type PointSig.
  Parameter t : Set.
  Parameter point : (True = True) -> t.
  Parameter certificate : t -> True = True.
  Parameter eta : forall f : t -> Prop,
    f = (fun x => f (point (eq_trans (certificate x) eq_refl))).
End PointSig.

Module Point : PointSig.
  Set Primitive Projections.
  Record carrier : Set := mk { cert : True = True }.
  Definition t := carrier.
  Definition point := mk.
  Definition certificate := cert.
  Lemma eta : forall f : t -> Prop,
    f = (fun x => f (point (eq_trans (certificate x) eq_refl))).
  Proof. reflexivity. Qed.
End Point.

Unset Elimination Schemes.
Inductive marked : Point.t -> Prop := hit : marked (Point.point eq_refl).
Lemma total : marked =
  (fun x : Point.t => marked (Point.point (eq_trans (Point.certificate x) eq_refl))).
Proof. apply Point.eta. Qed.
Print Assumptions total.
