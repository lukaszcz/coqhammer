(* Translation-shape harness for Hammer InversionGuardOmission.  The Makefile
   redirects this file's output to guard_omission_transl.out and its dumps to
   a temporary directory; check-guard-omission-transl.sh asserts on both.

   By default the generic inversion axiom of a family has no typing guard on
   any parameter or index: its only typing antecedent is the family atom, the
   guard of the subject.  Propositional premises and the whole consequent
   stay, and every other axiom keeps its guards.  Each part of the output
   below starts with a line "guard_omission: <part>" printed by idtac, which
   the checker splits the output at.  Hammer_transl keeps its caches across
   calls, so every flip of an option is followed by Hammer_cleanup;
   hammer_dump cleans the translation itself. *)

From Hammer Require Import Hammer.
From Stdlib Require Import Lists.List.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

Inductive fin : nat -> Set :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).

Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).

(* A polymorphic predicate with a parameter of product type and an index at
   its type variable. *)
Inductive holds (A : Type) (P : A -> Prop) : A -> Prop :=
| holds_intro : forall x, P x -> holds A P x.

(* A family with a proof parameter: its type is a proposition, so the inverse
   has it as a premise, which stays. *)
Inductive below (n : nat) (h : 0 < n) : nat -> Prop :=
| below_intro : forall m, m < n -> below n h m.

(* A family indexed by an enumeration: the guard of its index is the expanded
   disjunction over the constructors of bool. *)
Inductive flagged : bool -> Set :=
| flag_on : flagged true
| flag_off : nat -> flagged false.

(* A family with an erased payload slot: the proof field of the constructor
   is erased from the constructor term, and its proposition stays in the
   consequent. *)
Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> 0 < n -> packet n.

Lemma vec_poly : forall (A : Type) (n : nat) (v : vec A n), v = v.
Proof. reflexivity. Qed.

Goal True. idtac "guard_omission: default". exact I. Qed.

Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "ev".
Hammer_transl "list".
Hammer_transl "holds".
Hammer_transl "below".
Hammer_transl "flagged".
Hammer_transl "packet".
Hammer_transl "List.Add".
Hammer_transl "vcons".
Hammer_transl "vec_poly".

Goal True. idtac "guard_omission: off". exact I. Qed.

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "ev".
Hammer_transl "list".
Hammer_transl "holds".
Hammer_transl "below".
Hammer_transl "flagged".
Hammer_transl "packet".
Hammer_transl "List.Add".
Hammer_transl "vcons".
Hammer_transl "vec_poly".

(* ClosureGuards takes precedence over the omission: the inverse is the same
   with the omission on and off. *)
Goal True. idtac "guard_omission: closure-off". exact I. Qed.

Set Hammer ClosureGuards.
Hammer_cleanup.
Hammer_transl "vec".
Hammer_transl "ev".

Goal True. idtac "guard_omission: closure-on". exact I. Qed.

Set Hammer InversionGuardOmission.
Hammer_cleanup.
Hammer_transl "vec".
Hammer_transl "ev".

Unset Hammer ClosureGuards.
Hammer_cleanup.

(* On, off and on again in one process, through the problem of one goal. *)
Set Hammer Predictions 16.

Goal forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y.
Proof.
  intros n x.
  hammer_dump "omission-on1.p".
  Unset Hammer InversionGuardOmission.
  hammer_dump "omission-off.p".
  Set Hammer InversionGuardOmission.
  hammer_dump "omission-on2.p".
Abort.
