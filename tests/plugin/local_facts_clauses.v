(* The problem of a goal over h : fin (S n) with Hammer LocalFacts set,
   dumped as local-facts-clauses.p: check-local-facts.sh counts the
   clauses E's clausifier makes of the local fact of h. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

Set Hammer Predictions 16.
Set Hammer LocalFacts.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "local-facts-clauses.p". Abort.
