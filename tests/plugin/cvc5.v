(* CVC5 reads SMT-LIB instead of TPTP and answers with an unsat core.  It is
   the only enabled prover here and SAutoLimit 0 skips the sauto pretactic
   phase, so `hammer` succeeds only if the SMT-LIB problem is well formed,
   CVC5's unsat is recognised and the premise names in its core are read back.
   The first goal runs the greedy schedule, the second the single-problem path
   followed by minimization. *)

From Hammer Require Import Hammer.
From Stdlib Require Import Arith List.

Set Hammer SAutoLimit 0.
Unset Hammer Vampire.
Unset Hammer Z3.
Unset Hammer Eprover.
Set Hammer CVC5.

Lemma cvc5_length_tl : forall {A} (l : list A), length (tl l) <= length l.
Proof. hammer. Qed.

Set Hammer GSMode 0.
Set Hammer MinimizationThreshold 1.

Lemma cvc5_add_comm : forall n m : nat, n + m = m + n.
Proof. hammer. Qed.
