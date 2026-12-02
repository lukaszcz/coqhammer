(* The local facts of hypotheses against their declarations: with Hammer
   LocalFacts set, one goal over a hypothesis of each family below is
   dumped with the guards omitted ("local-facts-default.p"), stated
   ("local-facts-guarded.p") and closed ("local-facts-closure.p"), and so
   is the goal of x : fin 0, whose fact is $false.  check-consistency.sh
   derives each fact from the rest of its problem with every local fact
   removed, checks that no prover refutes the problem of the families with
   the facts present, and that one refutes each problem of fin 0.  At 96
   predictions the premises hold the declarations of every family and of
   nat, so that a fact follows from the rest of its problem. *)

From Hammer Require Import Hammer.

Parameter P : nat -> Prop.

(* One constructor: P i, the equation of h and the witnesses. *)
Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> P n -> packet n.

(* At 0 and at S n, one survivor each. *)
Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

(* At S n both constructors survive; at 0 none. *)
Inductive fin : nat -> Type :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).

(* At 2, one survivor with n := 0. *)
Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).

(* A dependent pair, with no index. *)
Inductive dpair (A : Type) (B : A -> Type) : Type :=
| dp : forall a : A, B a -> dpair A B.

Set Hammer Predictions 96.
Set Hammer LocalFacts.

Notation over_hypotheses :=
  (forall A i n (h : packet i) (v0 : vec A 0) (vs : vec A (S n))
     (f : fin (S n)) (e : ev 2) (p : dpair nat fin), i = i).

Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-default.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-default.p". Abort.
Unset Hammer InversionGuardOmission.
Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-guarded.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-guarded.p". Abort.
Set Hammer InversionGuardOmission.
Set Hammer ClosureGuards.
Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-closure.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-closure.p". Abort.
