(* Translation-shape harness for Hammer MembershipBridge.  The Makefile
   redirects this file's output to membership_bridge_transl.out and its dumps
   to a temporary directory; check-membership-bridge-transl.sh asserts on
   both.

   A guard at an enumeration, subset or empty type is stated by its
   expansion.  With Hammer MembershipBridge set, which the file sets first
   (it is unset by default), every such type that occurs as a term gets the
   bridge [forall fv x. $HasType(x, T) <=> G(x, T)], with [G] the expansion,
   under the name $_member_<n>, shared by every declaration that mentions
   the type instance.  The bundle of each declaration is printed after a
   line "membership_bridge: <part> <declaration>", which the checker splits
   the output at; the part "off" is translated with the switch unset.
   Hammer_transl keeps its caches across calls, so every flip of an option
   is followed by Hammer_cleanup; hammer_dump cleans the translation
   itself. *)

From Hammer Require Import Hammer.

Set Hammer MembershipBridge.

Parameter Q : forall A : Type, A -> Prop.
Axiom q_all : forall (A : Type) (a : A), Q A a.

(* An enumeration, a subset and an empty type, each in term position. *)
Lemma q_bool : Q bool true.
Proof. apply q_all. Qed.

Lemma q_zero : Q {n : nat | n = 0} (exist _ 0 eq_refl).
Proof. apply q_all. Qed.

Lemma q_empty : forall x : Empty_set, Q Empty_set x.
Proof. intro x. apply q_all. Qed.

(* A type definition gets no bridge: its unfolding axiom states that its
   membership is the guard at its body. *)
Definition flag := bool.

Lemma q_flag : Q flag true.
Proof. apply q_all. Qed.

(* Two declarations that mention bool as a term, inside list bool. *)
Definition bools0 : list bool := nil.
Definition bools1 (l : list bool) : list bool := cons true l.

(* bool in guard position only. *)
Parameter P : bool -> Prop.
Lemma guard_only : forall b : bool, P b -> P b.
Proof. auto. Qed.

(* A family that is regular at a data parameter and an enumeration at a
   proposition, where the field of its constructor is a proof.  The instance at
   a variable R : Prop gets no bridge, which would speak for wrap nat as well;
   neither does an instance over a variable that is a type, a type family or a
   predicate.  A variable that is a term does not stop the bridge, which is
   closed over it. *)
Inductive wrap (A : Type) : Type := Wrap : A -> wrap A.

Lemma q_wrap_nat : forall x : wrap nat, Q (wrap nat) x.
Proof. intro x. apply q_all. Qed.

Lemma q_wrap_prop : forall (R : Prop) (x : wrap R), Q (wrap R) x.
Proof. intros R x. apply q_all. Qed.

(* A proof of wrap True, a proposition by template polymorphism: its type is
   converted as a formula, which no membership atom ranges over, and gets no
   bridge there.  As a term, wrap True is an enumeration and gets one. *)
Definition wrapT : wrap True := Wrap True I.

Lemma q_wrap_true : forall x : wrap True, Q (wrap True) x.
Proof. intro x. apply q_all. Qed.

Lemma q_sig_type : forall (A : Type) (a : A) (y : {x : A | x = a}), Q _ y.
Proof. intros A a y. apply q_all. Qed.

Lemma q_family : forall (F : nat -> Type) (y : {x : F 0 | True}), Q _ y.
Proof. intros F y. apply q_all. Qed.

Lemma q_pred : forall (p : nat -> Prop) (y : {m : nat | p m}), Q _ y.
Proof. intros p y. apply q_all. Qed.

Lemma q_below : forall (n : nat) (y : {m : nat | m < n}), Q _ y.
Proof. intros n y. apply q_all. Qed.

(* A subset type whose predicate is a match on its element.  The guard of a
   variable of that type is expanded once, with the bridge on and off: the
   lifted match closes over the variable, and its guard there is the typing
   atom. *)
Lemma q_self : forall y : {b : bool | if b then True else False}, Q _ y.
Proof. intro y. apply q_all. Qed.

(* A type whose bridge mints a symbol at each conversion gets no bridge: the
   type term of its bridge, or the expansion of its guard there, would hold a
   symbol that no other formula mentions.  The two propositions of the sumbool
   are lifted per conversion, and so is the let in the predicate of the subset
   type. *)
Lemma q_sumbool : forall s : {0 = 1} + {0 <> 1}, Q _ s.
Proof. intro s. apply q_all. Qed.

Lemma q_let :
  forall y : @sig nat (let k := 0 in fun z => z = k),
    Q (@sig nat (let k := 0 in fun z => z = k)) y.
Proof. intro y. apply q_all. Qed.

(* A symbol minted by the expansion of the guard in the bridge: the predicate
   of the subset type holds a proposition in term position, which the
   expansion lifts. *)
Parameter f : Prop -> nat.

Lemma q_fp : forall y : {x : nat | f (0 = 0) = x}, Q _ y.
Proof. intro y. apply q_all. Qed.

(* The other lifts minted at each conversion, in the parameter of an
   enumeration: a match on a proof, whose lift is cached under the ordinal of
   its occurrence, and a cast. *)
Inductive tag (n : nat) : Type := tag1 | tag2.

Lemma q_proof_case :
  forall (p : True /\ True) (y : tag (match p with conj _ _ => 0 end)), Q _ y.
Proof. intros p y. apply q_all. Qed.

Lemma q_cast : forall y : tag (0 <: nat), Q _ y.
Proof. intro y. apply q_all. Qed.

Goal True.
  idtac "membership_bridge: on q_bool". Hammer_transl "q_bool".
  idtac "membership_bridge: on q_zero". Hammer_transl "q_zero".
  idtac "membership_bridge: on q_empty". Hammer_transl "q_empty".
  idtac "membership_bridge: on q_flag". Hammer_transl "q_flag".
  idtac "membership_bridge: on flag". Hammer_transl "flag".
  idtac "membership_bridge: on bools0". Hammer_transl "bools0".
  idtac "membership_bridge: on bools1". Hammer_transl "bools1".
  idtac "membership_bridge: on guard_only". Hammer_transl "guard_only".
  idtac "membership_bridge: on q_wrap_nat". Hammer_transl "q_wrap_nat".
  idtac "membership_bridge: on q_wrap_prop". Hammer_transl "q_wrap_prop".
  idtac "membership_bridge: on wrapT". Hammer_transl "wrapT".
  idtac "membership_bridge: on q_wrap_true". Hammer_transl "q_wrap_true".
  idtac "membership_bridge: on q_sig_type". Hammer_transl "q_sig_type".
  idtac "membership_bridge: on q_family". Hammer_transl "q_family".
  idtac "membership_bridge: on q_pred". Hammer_transl "q_pred".
  idtac "membership_bridge: on q_below". Hammer_transl "q_below".
  idtac "membership_bridge: on q_self". Hammer_transl "q_self".
  idtac "membership_bridge: on q_sumbool". Hammer_transl "q_sumbool".
  idtac "membership_bridge: on q_let". Hammer_transl "q_let".
  idtac "membership_bridge: on q_fp". Hammer_transl "q_fp".
  idtac "membership_bridge: on q_proof_case". Hammer_transl "q_proof_case".
  idtac "membership_bridge: on q_cast". Hammer_transl "q_cast".
  exact I.
Qed.

(* A cache hit in a fresh translation: the bridge made for bools0 travels with
   the bundle of bools1. *)
Hammer_cleanup.
Goal True.
  idtac "membership_bridge: hit bools0". Hammer_transl "bools0".
  exact I.
Qed.
Hammer_dump_transl "bools1" "bridge-hit.p".

Unset Hammer MembershipBridge.
Hammer_cleanup.
Goal True.
  idtac "membership_bridge: off q_bool". Hammer_transl "q_bool".
  idtac "membership_bridge: off q_zero". Hammer_transl "q_zero".
  idtac "membership_bridge: off q_empty". Hammer_transl "q_empty".
  idtac "membership_bridge: off q_flag". Hammer_transl "q_flag".
  idtac "membership_bridge: off flag". Hammer_transl "flag".
  idtac "membership_bridge: off bools0". Hammer_transl "bools0".
  idtac "membership_bridge: off bools1". Hammer_transl "bools1".
  idtac "membership_bridge: off guard_only". Hammer_transl "guard_only".
  idtac "membership_bridge: off q_wrap_nat". Hammer_transl "q_wrap_nat".
  idtac "membership_bridge: off q_wrap_prop". Hammer_transl "q_wrap_prop".
  idtac "membership_bridge: off wrapT". Hammer_transl "wrapT".
  idtac "membership_bridge: off q_wrap_true". Hammer_transl "q_wrap_true".
  idtac "membership_bridge: off q_sig_type". Hammer_transl "q_sig_type".
  idtac "membership_bridge: off q_family". Hammer_transl "q_family".
  idtac "membership_bridge: off q_pred". Hammer_transl "q_pred".
  idtac "membership_bridge: off q_below". Hammer_transl "q_below".
  idtac "membership_bridge: off q_self". Hammer_transl "q_self".
  idtac "membership_bridge: off q_sumbool". Hammer_transl "q_sumbool".
  idtac "membership_bridge: off q_let". Hammer_transl "q_let".
  idtac "membership_bridge: off q_fp". Hammer_transl "q_fp".
  idtac "membership_bridge: off q_proof_case". Hammer_transl "q_proof_case".
  idtac "membership_bridge: off q_cast". Hammer_transl "q_cast".
  exact I.
Qed.
Set Hammer MembershipBridge.

(* Under ClosureGuards the bridge of bool, which has no free variable, is the
   same, the instances over a type variable get none, and the bridge closed
   over a term variable guards it. *)
Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True.
  idtac "membership_bridge: closure q_bool". Hammer_transl "q_bool".
  idtac "membership_bridge: closure q_wrap_prop". Hammer_transl "q_wrap_prop".
  idtac "membership_bridge: closure q_sig_type". Hammer_transl "q_sig_type".
  idtac "membership_bridge: closure q_below". Hammer_transl "q_below".
  exact I.
Qed.
Unset Hammer ClosureGuards.
Hammer_cleanup.
Goal True. idtac "membership_bridge: end". exact I. Qed.

(* A problem with both declarations of list bool holds their bridge once. *)
Set Hammer Predictions 16.

Goal bools1 bools0 = bools1 bools0.
Proof.
  hammer_dump "bridge-both.p".
Abort.

(* On, off and on again in one process, through the problem of one goal,
   without and under ClosureGuards. *)
Goal forall b : bool, Q bool b.
Proof.
  intro b.
  hammer_dump "bridge-on1.p".
  Unset Hammer MembershipBridge.
  hammer_dump "bridge-off.p".
  Set Hammer MembershipBridge.
  hammer_dump "bridge-on2.p".
  Set Hammer ClosureGuards.
  hammer_dump "bridge-closure-on1.p".
  Unset Hammer MembershipBridge.
  hammer_dump "bridge-closure-off.p".
  Set Hammer MembershipBridge.
  hammer_dump "bridge-closure-on2.p".
  Unset Hammer ClosureGuards.
Abort.
