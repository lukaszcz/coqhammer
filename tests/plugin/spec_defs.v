(* Declarations shared by fake_provers.v, hook_modes.v and spec_transl.v.
   The ATP outputs in cores/ name axioms after this module's declarations. *)

Parameter P : nat -> Prop.

Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> P n -> packet n.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

Inductive fin : nat -> Set :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).

Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).
