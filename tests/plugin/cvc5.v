(* CVC5 reads SMT-LIB instead of TPTP and answers with an unsat core.  It is
   the only enabled prover here and SAutoLimit 0 skips the sauto pretactic
   phase, so `hammer` succeeds only if the SMT-LIB problem is well formed,
   CVC5's unsat is recognised and the premise names in its core are read back.
   The first goal runs the greedy schedule, the others the non-greedy
   single-problem path. *)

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

Lemma cvc5_add_comm : forall n m : nat, n + m = m + n.
Proof. hammer. Qed.

(* A family large enough for the translator to use constructor bits instead
   of pairwise disequalities. *)
Inductive tag := T0 | T1 | T2 | T3 | T4 | T5 | T6 | T7.

Lemma cvc5_distinct_tags : T0 <> T7.
Proof. hammer []. Qed.
