(* A sealed-record limit, over the definitions of omission_limit_sealed.v.
   Erasure makes marked hold at every object through total; without the
   guard of its index, the inverse of marked then makes every object equal
   Point.point, the truth values included.  Each hammer call writes its
   problem to a file under TMPDIR and names it in the debug output, the
   first with the switch off and the second with it on.
   check-omission-limits.sh dumps a false goal over these definitions with
   Hammer InversionGuardOmission off and on, and asks the ATPs to refute the
   axioms of each problem alone.  It is a documented limit of the omission,
   not a regression: with the switch on those axioms are contradictory. *)

From Hammer Require Import Hammer.
Require Import omission_limit_sealed.

Set Hammer SAutoLimit 0.
Set Hammer ATPLimit 1.
Set Hammer GSMode 0.
Unset Hammer Z3.
Unset Hammer CVC4.
Unset Hammer Eprover.
Set Hammer Debug.

Goal True = False.
Proof.
  Unset Hammer InversionGuardOmission.
  Fail hammer [total hit marked].
  Set Hammer InversionGuardOmission.
  Fail hammer [total hit marked].
Abort.

Lemma false_goal : ~ (True = False).
Proof. intro h. rewrite <- h. exact I. Qed.
Print Assumptions false_goal.
