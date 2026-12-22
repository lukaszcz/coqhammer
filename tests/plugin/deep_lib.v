(* An axiom too deep for the stack that deep_premise.v is compiled with. *)

From Stdlib Require Import PArith.

Parameter A : Prop.
Parameter P Q : nat -> Prop.
Axiom small : forall n, P n -> Q n.
Axiom deep : ltac:(let t := eval cbv in (Pos.iter (fun X => A -> X) A 20000) in exact t).
