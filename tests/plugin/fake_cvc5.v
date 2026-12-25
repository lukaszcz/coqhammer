(* hammer with fake provers (fake_setup.v): CVC5, the dep: on batch and the
   goals with parts that are cleared or left out. *)
From Corelib Require Import PrimInt63.
Require Import fake_setup.

Set Hammer CVC5.
(* The time limit of CVC5 is in milliseconds. *)
Set Hammer ATPLimit 3.
(* fake-output: cores/g01-cvc5.out *)
Lemma cvc5_limit : forall n, packet n -> P n.
Proof. intros n h. hammer. Qed.
Set Hammer ATPLimit 20.

(* The dep: on batch is tried early on a goal that may need it, and never
   introduces an axiom without UIPAxiom. *)
(* fake-output: cores/vec-inverse.out *)
Lemma dep_goal : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. idtac "begin dep_goal". hammer. Qed.
Unset Hammer UIPAxiom.
(* fake-output: cores/vec-inverse.out *)
Lemma dep_goal_no_axiom : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. idtac "end dep_goal". Fail hammer. Abort.
Set Hammer UIPAxiom.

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

(* A hypothesis with an existential variable is a premise of the goal, so it is
   not cleared before reconstruction although no core can list it. *)
(* fake-output: cores/g01-cvc5.out *)
Lemma evar_hyp_kept : exists m, (packet m -> exists k, P k) /\ m = 0.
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

(* The value may spoil the other goal that has the variable, as with eauto. *)
(* fake-output: cores/g01-cvc5.out *)
Goal forall n, packet n -> exists m, P m /\ m = S m.
Proof. intros n h. eexists. split. hammer. Abort.
