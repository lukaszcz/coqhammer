(* Fixtures for the index-term reader of PLAN.md 3.1 (exposure, refolding,
   fallback).  Reproduce with the prototype of reader-prototype.patch installed:
     rocq c Reader.v > reader-on.log
     HAMMER_INDEX_TERMS=0 rocq c Reader.v > reader-off.log *)
From Hammer Require Import Hammer.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

(* stuck recursive function as the whole index *)
Inductive app2 : nat -> Set := mk2 : forall n m : nat, app2 (n + m).
(* constructor head exposed by one unfolding step; recursive call refolded *)
Inductive app3 : nat -> Set := mk3 : forall n m : nat, app3 (S n + m).
(* two unfolding steps *)
Inductive fam_2 : nat -> Set := mk2n : forall n : nat, fam_2 (2 + n).
(* literal constructor head over a stuck argument *)
Inductive fam_s : nat -> Set := mks : forall n m : nat, fam_s (S (n * m)).
(* field type and result *)
Inductive joined (A : Type) : nat -> Type :=
| join : forall n m, vec A (n + m) -> joined A (m + n).
(* predicate: constructor statement against inverse *)
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).

(* reduces to a bare field *)
Inductive fam_id : nat -> Set := mkid : forall n : nat, fam_id (id n).
(* stuck non-recursive definition: kept by name *)
Definition double (n : nat) := n + n.
Inductive fam_d : nat -> Set := mkd : forall n : nat, fam_d (double n).
(* [fun A => fix ...] shape: refold with the consumed parameter *)
Inductive fam_l : nat -> Set :=
| mkl : forall (x : nat) (l : list nat), fam_l (length (x :: l)).

(* fallback: mutual block, the other component cannot be refolded *)
Fixpoint f1 (n : nat) : nat := match n with 0 => 0 | S k => S (f2 k) end
with f2 (n : nat) : nat := match n with 0 => 0 | S k => f1 k end.
Inductive fam_m : nat -> Set := mkm : forall n : nat, fam_m (f1 (S n)).
(* fallback: a fixpoint the source hid inside another definition *)
Definition hid (n : nat) : nat :=
  S ((fix g (k : nat) : nat := match k with 0 => 0 | S k' => g k' end) n).
Inductive fam_h : nat -> Set := mkh : forall n : nat, fam_h (hid n).
(* fallback: fuel, 512 successors *)
Inductive fam_p : nat -> Set := mkp : fam_p (Nat.pow 2 9).

Hammer_transl "app2".   Hammer_transl "mk2".
Hammer_transl "app3".   Hammer_transl "mk3".
Hammer_transl "fam_2".  Hammer_transl "mk2n".
Hammer_transl "fam_s".  Hammer_transl "mks".
Hammer_transl "joined". Hammer_transl "join".
Hammer_transl "stepv".  Hammer_transl "st".
Hammer_transl "fam_id". Hammer_transl "mkid".
Hammer_transl "fam_d".  Hammer_transl "mkd".
Hammer_transl "fam_l".  Hammer_transl "mkl".
Hammer_transl "fam_m".  Hammer_transl "mkm".
Hammer_transl "fam_h".  Hammer_transl "mkh".
Hammer_transl "fam_p".  Hammer_transl "mkp".
