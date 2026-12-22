(* An enclosing Timeout that interrupts a tactic running in worker processes
   stops the workers.  The Makefile compiles this file with its output pipe
   also on descriptor 9, which a worker left running keeps open: a worker
   detaches itself from the standard descriptors only. *)

From Hammer Require Import Hammer.

Parameter P : nat -> nat -> nat -> Prop.
Axiom a1 : forall x y z, P x y z -> P y (S x) z.
Axiom a2 : forall x y z, P (S x) y z -> P x z (S y).
Axiom a3 : forall x y z, P x (S y) z -> P z y x.

Goal P 0 1 2 -> P 100 200 301.
Proof.
  Fail Timeout 1 best time: 50 use: a1, a2, a3.
  Fail Timeout 1 ptimeout 50 (do 1000 (do 1000 (do 1000 (do 1000 idtac)))).
Abort.
