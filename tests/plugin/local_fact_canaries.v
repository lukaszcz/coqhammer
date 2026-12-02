(* The local facts of hypotheses against their declarations: with Hammer
   LocalFacts set, one goal over a hypothesis of each family below is
   dumped with the guards omitted ("local-facts-default.p"), stated
   ("local-facts-guarded.p") and closed ("local-facts-closure.p"), and so
   is the goal of x : fin 0, whose fact is $false, and a goal over
   hypotheses whose facts consult the equalities of the context
   ("local-facts-eq-<setting>.p").  check-consistency.sh
   derives each fact from the rest of its problem with every local fact
   removed, the axioms of the equalities kept, checks that no prover
   refutes the problems of the families with the facts present, and that
   one refutes each problem of fin 0.  At 96
   predictions the premises hold the declarations of every family and of
   nat, so that a fact follows from the rest of its problem. *)

From Hammer Require Import Hammer.

Parameter P : nat -> Prop.

(* One constructor: P i, the equation of h and the witnesses. *)
Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> P n -> packet n.

(* At 0 and at S n, one survivor each; at S (S n) a chain of two layers,
   the field of vcons and its own. *)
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

(* At S (S n), the mutual chain of two layers: the field of evtS, of odt
   at S n, and its field, of evt at n. *)
Inductive evt : nat -> Set :=
| evt0 : evt 0
| evtS : forall n, odt n -> evt (S n)
with odt : nat -> Set :=
| odtS : forall n, evt n -> odt (S n).

(* A dependent pair, with no index. *)
Inductive dpair (A : Type) (B : A -> Type) : Type :=
| dp : forall a : A, B a -> dpair A B.

(* A family at a parameter whose index is of a family at that parameter:
   the fact of q : Qp a t identifies the parameters of mkTp through the
   equality of t and of 0 + a = a. *)
Inductive Tp (n : nat) : Type := mkTp : bool -> Tp n.
Inductive Qp (n : nat) : Tp n -> Prop := qp : forall b, Qp n (mkTp n b).

Set Hammer Predictions 96.
Set Hammer LocalFacts.

Notation over_hypotheses :=
  (forall A i n (h : packet i) (v0 : vec A 0) (vs : vec A (S n))
     (vs2 : vec A (S (S n))) (f : fin (S n)) (e : ev 2)
     (m : evt (S (S n))) (p : dpair nat fin), i = i).

(* fin at k with k = S m; Qp at t with t = mkTp (0 + a) true and
   0 + a = a, b solved; Qp at t2 with t2 = mkTp (0 + a2) false alone, the
   equation of the constructors left. *)
Notation over_equalities :=
  (forall k m (e : k = S m) (f : fin k) a (t : Tp a)
     (et : t = mkTp (0 + a) true) (e2 : 0 + a = a) (q : Qp a t) a2
     (t2 : Tp a2) (et2 : t2 = mkTp (0 + a2) false) (q2 : Qp a2 t2), k = k).

Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-default.p". Abort.
Goal over_equalities.
Proof. intros. hammer_dump "local-facts-eq-default.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-default.p". Abort.
Unset Hammer InversionGuardOmission.
Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-guarded.p". Abort.
Goal over_equalities.
Proof. intros. hammer_dump "local-facts-eq-guarded.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-guarded.p". Abort.
Set Hammer InversionGuardOmission.
Set Hammer ClosureGuards.
Goal over_hypotheses.
Proof. intros. hammer_dump "local-facts-closure.p". Abort.
Goal over_equalities.
Proof. intros. hammer_dump "local-facts-eq-closure.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "local-facts-fin0-closure.p". Abort.
