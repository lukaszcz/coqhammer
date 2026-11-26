(* A polymorphic restatement of the sealed-record limit: only is declared
   with no reference to the sealed carrier, and total states the eta
   equality at only Point.t pt.  Without the guard of its index, the
   inverse of only makes every object equal pt.  Each hammer call writes
   its problem to a file under TMPDIR and names it in the debug output, the
   first with the switch off and the second with it on.
   check-omission-limits.sh dumps a false goal over these definitions with
   Hammer InversionGuardOmission off and on, and asks the ATPs to refute the
   axioms of each problem alone.  It is a documented limit of the omission,
   not a regression: with the switch on those axioms are contradictory. *)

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
(* A polymorphic predicate declared with no reference to the sealed carrier. *)
Inductive only (A : Type) (a : A) : A -> Prop := only_refl : only A a a.

Definition pt := Point.point eq_refl.
Lemma total : only Point.t pt =
  (fun x : Point.t => only Point.t pt (Point.point (eq_trans (Point.certificate x) eq_refl))).
Proof. apply Point.eta. Qed.
Print Assumptions total.

Set Hammer SAutoLimit 0.
Set Hammer ATPLimit 2.
Set Hammer GSMode 0.
Unset Hammer Z3.
Unset Hammer CVC4.
Unset Hammer Vampire.
Set Hammer Debug.

Goal True = False.
Proof.
  Unset Hammer InversionGuardOmission.
  Fail hammer [total only_refl only pt].
  Set Hammer InversionGuardOmission.
  Fail hammer [total only_refl only pt].
Abort.
