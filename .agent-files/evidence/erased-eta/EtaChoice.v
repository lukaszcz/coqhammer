From Hammer Require Import Hammer.
Require Import EtaSem.

Set Hammer SAutoLimit 0.
Set Hammer ATPLimit 1.
Set Hammer GSMode 0.
Unset Hammer Z3.
Unset Hammer CVC4.
Unset Hammer Eprover.
Set Hammer Debug.

Goal True = False.
Proof. Fail hammer [total hit marked]. Abort.

Lemma false_goal : ~ (True = False).
Proof. intro h. rewrite <- h. exact I. Qed.
Print Assumptions false_goal.
