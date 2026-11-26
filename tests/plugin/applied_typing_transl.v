(* Translation-shape harness for Hammer AppliedTyping.  The Makefile
   redirects this file's output to applied_typing_transl.out and its dumps to
   a temporary directory; check-applied-typing-transl.sh asserts on both.

   A constant whose type is a product with a target that is not a
   proposition has two typing axioms: $_typeof_<c>, the membership of <c> in
   its lifted type, and $_typeof_<c>$applied, the applied form of that type
   at <c>: every argument guarded, every proof argument a premise, the
   saturated application in the result type.  The bundle of each declaration
   is printed after a line "applied_typing: <part> <declaration>", which the
   checker splits the output at.  Hammer_transl keeps its caches across
   calls, so every flip of an option is followed by Hammer_cleanup;
   hammer_dump cleans the translation itself. *)

From Hammer Require Import Hammer.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).

(* A predicate that is a parameter, and a constructor with a proof field
   about it between two data fields. *)
Parameter P : nat -> Prop.

Inductive dpack : nat -> Set :=
| dmk : forall n, ~ P n -> nat -> nat -> dpack n.

(* A function into an enumeration: its type has erasable content, and its
   two typing axioms are conjoined under the first name with the switch
   off. *)
Definition is_zero (n : nat) : bool :=
  match n with 0 => true | S _ => false end.

(* A predicate on an enumeration: its type has erasable content and a target
   that is a proposition, and it has the same two typing axioms. *)
Inductive light : Type := red | green.

Definition lit (l : light) : Prop :=
  match l with red => True | green => False end.

(* The library constructor exist of the subset type sig, whose application is
   erased to its carrier: the applied form of its type concludes the
   conjunction of two of its own premises. *)
Goal True.
  idtac "applied_typing: default S". Hammer_transl "S".
  idtac "applied_typing: default vcons". Hammer_transl "vcons".
  idtac "applied_typing: default vec". Hammer_transl "vec".
  idtac "applied_typing: default list". Hammer_transl "list".
  idtac "applied_typing: default Nat.add". Hammer_transl "Nat.add".
  idtac "applied_typing: default ev". Hammer_transl "ev".
  idtac "applied_typing: default P". Hammer_transl "P".
  idtac "applied_typing: default dmk". Hammer_transl "dmk".
  idtac "applied_typing: default is_zero". Hammer_transl "is_zero".
  idtac "applied_typing: default lit". Hammer_transl "lit".
  idtac "applied_typing: default exist". Hammer_transl "exist".
  exact I.
Qed.

Unset Hammer AppliedTyping.
Hammer_cleanup.
Goal True.
  idtac "applied_typing: off S". Hammer_transl "S".
  idtac "applied_typing: off vcons". Hammer_transl "vcons".
  idtac "applied_typing: off vec". Hammer_transl "vec".
  idtac "applied_typing: off list". Hammer_transl "list".
  idtac "applied_typing: off Nat.add". Hammer_transl "Nat.add".
  idtac "applied_typing: off ev". Hammer_transl "ev".
  idtac "applied_typing: off P". Hammer_transl "P".
  idtac "applied_typing: off dmk". Hammer_transl "dmk".
  idtac "applied_typing: off is_zero". Hammer_transl "is_zero".
  idtac "applied_typing: off lit". Hammer_transl "lit".
  idtac "applied_typing: off exist". Hammer_transl "exist".
  exact I.
Qed.

Set Hammer AppliedTyping.
Hammer_cleanup.
Goal True.
  idtac "applied_typing: on S". Hammer_transl "S".
  idtac "applied_typing: on vcons". Hammer_transl "vcons".
  idtac "applied_typing: on vec". Hammer_transl "vec".
  idtac "applied_typing: on list". Hammer_transl "list".
  idtac "applied_typing: on Nat.add". Hammer_transl "Nat.add".
  idtac "applied_typing: on ev". Hammer_transl "ev".
  idtac "applied_typing: on P". Hammer_transl "P".
  idtac "applied_typing: on dmk". Hammer_transl "dmk".
  idtac "applied_typing: on is_zero". Hammer_transl "is_zero".
  idtac "applied_typing: on lit". Hammer_transl "lit".
  idtac "applied_typing: on exist". Hammer_transl "exist".
  exact I.
Qed.

(* ClosureGuards does not touch the typing axioms of a closed type. *)
Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True.
  idtac "applied_typing: closure S". Hammer_transl "S".
  idtac "applied_typing: closure vcons". Hammer_transl "vcons".
  exact I.
Qed.
Unset Hammer AppliedTyping.
Hammer_cleanup.
Goal True.
  idtac "applied_typing: closure-off S". Hammer_transl "S".
  idtac "applied_typing: closure-off vcons". Hammer_transl "vcons".
  exact I.
Qed.
Set Hammer AppliedTyping.
Unset Hammer ClosureGuards.
Hammer_cleanup.
Goal True. idtac "applied_typing: end". exact I. Qed.

(* A local hypothesis of function type, on, off and on again in one process,
   by default and under ClosureGuards. *)
Set Hammer Predictions 16.

Goal forall (f : nat -> nat) (n : nat), f (S n) = f (S n).
Proof.
  intros f n.
  hammer_dump "applied-on1.p".
  Unset Hammer AppliedTyping.
  hammer_dump "applied-off.p".
  Set Hammer AppliedTyping.
  hammer_dump "applied-on2.p".
  Set Hammer ClosureGuards.
  hammer_dump "applied-closure-on.p".
  Unset Hammer AppliedTyping.
  hammer_dump "applied-closure-off.p".
  Set Hammer AppliedTyping.
  Unset Hammer ClosureGuards.
Abort.

(* A plain non-recursive definition whose type is a product without erasable
   content, by default, off and on again.  It follows the goal above, whose
   premise selection it would change. *)
Definition twice (f : nat -> nat) (n : nat) : nat := f (f n).

Hammer_cleanup.
Goal True. idtac "applied_typing: default twice". Hammer_transl "twice". exact I. Qed.
Unset Hammer AppliedTyping.
Hammer_cleanup.
Goal True. idtac "applied_typing: off twice". Hammer_transl "twice". exact I. Qed.
Set Hammer AppliedTyping.
Hammer_cleanup.
Goal True. idtac "applied_typing: on twice". Hammer_transl "twice". exact I. Qed.
