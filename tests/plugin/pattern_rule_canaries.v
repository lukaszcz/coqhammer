(* The pattern rules of indexed families against their declarations: with
   Hammer PredicatePatternRules and Hammer DataPatternRules set, one goal
   over all the families below is dumped with the guards omitted
   ("pattern-rules-default.p"), stated ("pattern-rules-guarded.p") and
   closed ("pattern-rules-closure.p").  check-consistency.sh derives each
   rule from the rest of its problem with every pattern rule removed, and
   checks that no prover refutes the problem with the rules present.  At 96
   predictions the premises hold the declarations of every family and of
   its index types.  The guarded and the closed problems are dumped with
   Hammer MembershipBridge set: with the guards stated, deriving the rules
   of lb at true :: l and at false :: l from the generic inverse needs the
   typing atoms of true and false at bool, which only the bridge of bool
   gives.  The problem with the guards omitted is dumped at the default,
   without the bridge. *)

From Hammer Require Import Hammer.
From Stdlib Require Import List.

(* Leaves at O and at S (S n). *)
Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).

(* Data families at nat: one field of a parameter type, one with none. *)
Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).
Inductive fin : nat -> Type :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).

(* A proof parameter, h, and a proof field of its type. *)
Inductive pp (Q : Prop) (h : Q) : nat -> Prop :=
| pp0 : pp Q h 0
| ppS : forall n, Q -> pp Q h n -> pp Q h (S n).

(* A second index typed by the first: the split of n is substituted in the
   type of w, a family of n. *)
Inductive wrapn (n : nat) : Set := wn : nat -> wrapn n | wn2 : wrapn n.
Inductive G : forall n : nat, wrapn n -> Prop :=
| g1 : forall n x, G (S n) (wn (S n) x)
| g2 : G 0 (wn2 0)
| g3 : forall n w, G n w -> G (S (S n)) (wn2 (S (S n))).
Inductive Gd : forall n : nat, wrapn n -> Type :=
| gd1 : forall n x, Gd (S n) (wn (S n) x)
| gd2 : Gd 0 (wn2 0).

(* An index type with a proof field, n > 0, in a predicate and in a data
   family. *)
Inductive tg : Type := tg1 : forall n, n > 0 -> nat -> tg | tg2 : tg.
Inductive pg : tg -> Prop :=
| pg1 : forall n p, pg (tg1 n p 0)
| pg2 : pg tg2.
Inductive dg : tg -> Type :=
| dg1 : forall n p, dg (tg1 n p 0)
| dg2 : dg tg2.

(* A leaf at depth 2, x :: y :: l. *)
Inductive lv2 (A : Type) : list A -> Type :=
| l0 : lv2 A nil
| l2 : forall x y l, lv2 A l -> lv2 A (x :: y :: l).

(* Leaves split at both index positions. *)
Inductive R2 : nat -> nat -> Prop :=
| r1 : forall n, R2 n (S n)
| r2 : forall n, R2 (S (S n)) n
| r3 : R2 0 0.

(* A mutual block. *)
Inductive evn : nat -> Prop :=
| evn0 : evn 0
| evnS : forall n, odd n -> evn (S n)
with odd : nat -> Prop :=
| oddS : forall n, evn n -> odd (S n).

(* An index of type list bool. *)
Inductive lb : list bool -> Prop :=
| lb1 : lb nil
| lb2 : forall l, lb l -> lb (cons true l).

Set Hammer Predictions 96.
Set Hammer PredicatePatternRules.
Set Hammer DataPatternRules.

Notation over_families :=
  (forall n m t l b (w : wrapn n), ev n -> pp True I n -> G n w -> pg t ->
     R2 n m -> evn n -> odd m -> lb b ->
     forall (v : vec bool n) (f : fin n) (g : Gd n w) (d : dg t)
       (u : lv2 nat l),
     v = v /\ f = f /\ g = g /\ d = d /\ u = u).

Hammer_cleanup.
Goal over_families.
Proof. hammer_dump "pattern-rules-default.p". Abort.
Set Hammer MembershipBridge.
Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal over_families.
Proof. hammer_dump "pattern-rules-guarded.p". Abort.
Set Hammer InversionGuardOmission.
Set Hammer ClosureGuards.
Hammer_cleanup.
Goal over_families.
Proof. hammer_dump "pattern-rules-closure.p". Abort.
Unset Hammer MembershipBridge.
