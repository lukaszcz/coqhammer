(* Function-valued constructor result indices, as translated at ba29cd0.
   Reproduce with the workspace switch:  rocq c IndexTerms.v > dump.log *)
From Hammer Require Import Hammer.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

(* stuck recursive function as the whole index *)
Inductive app2 : nat -> Set :=
| mk2 : forall n m : nat, app2 (n + m).

(* constructor head exposed only by reduction *)
Inductive app3 : nat -> Set :=
| mk3 : forall n m : nat, app3 (S n + m).

(* function-valued index in a field type as well as in the result *)
Inductive joined (A : Type) : nat -> Type :=
| join : forall n m, vec A (n + m) -> joined A (m + n).

(* predicate: compare the constructor axiom with the inverse *)
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).

Hammer_transl "app2".
Hammer_transl "mk2".
Hammer_transl "app3".
Hammer_transl "mk3".
Hammer_transl "joined".
Hammer_transl "join".
Hammer_transl "stepv".
Hammer_transl "st".
