(* The translation options, each at its default and flipped, on small
   declarations.  Every Redirect writes the output of one command to
   spec_transl.d/<name>.out and every hammer_dump a problem to spec_transl.d/
   (COQHAMMER_DUMP_DIR); check-spec-transl.sh asserts on them.  Every flip is
   followed by Hammer_cleanup, which empties the translation cache. *)

From Hammer Require Import Hammer.
Require Import spec_defs.
Set Warnings "-default-output-directory".
Set Hammer Predictions 16.

Inductive tagged : nat -> Set := tg : forall n, tagged n.
Parameter fb : {n : nat | 0 < n} -> bool.
Fixpoint even (n : nat) : bool := match n with O => true | S k => odd k end
with odd (n : nat) : bool := match n with O => false | S k => even k end.
Inductive app3 : nat -> Set := mk3 : forall n m : nat, app3 (S n + m).
Parameter Q : forall A : Type, A -> Prop.
Axiom q_bool : Q bool true.
Axiom q_empty : forall x : Empty_set, Q _ x.
Inductive codes : Set :=
| Code0 | Code1 | Code2 | Code3 | Code4 | Code5 | Code6 | Code7 | Code8 | Code9.
Inductive mixed : forall b, match b return Type with true => True | _ => nat end
  -> Prop :=
| mixed0 : mixed false 0
| mixed1 : forall p : True, mixed true p -> mixed true p.
Definition refl0 : 0 = 0 := eq_refl.
Inductive J (p : 0 = 0) : Set := jc : J p | jd : nat -> J p.
Inductive at_refl : J refl0 -> Prop := ar : at_refl (jc eq_refl).
Parameter R : Prop.
Parameter r : R.
Inductive tyidx : forall A : Type, A -> nat -> Prop :=
| ti0 : forall A (a : A), tyidx A a 0
| ti1 : forall p : R, tyidx R p 0 -> tyidx R p 1.
Inductive huge : nat -> Prop :=
| huge0 : huge 0
| huge1 : forall n, huge n -> huge (S n)
| huge2 : huge 4000.

Redirect "spec_transl.d/d_vec" Hammer_transl "vec".
Redirect "spec_transl.d/d_ev" Hammer_transl "ev".
Redirect "spec_transl.d/d_tagged" Hammer_transl "tagged".
Redirect "spec_transl.d/d_S" Hammer_transl "S".
Redirect "spec_transl.d/d_even" Hammer_transl "even".
Hammer_dump_transl "even" "even.p".
Redirect "spec_transl.d/d_app3" Hammer_transl "app3".
Redirect "spec_transl.d/d_q_bool" Hammer_transl "q_bool".
Redirect "spec_transl.d/d_codes" Hammer_transl "codes".
Redirect "spec_transl.d/d_mixed" Hammer_transl "mixed".

Goal forall n (h : ev (S (S n))) (x : fin 0) (g : nat -> nat) k m
    (e : k = S m) (y : fin k), ev n.
Proof.
  intros n h x g k m e y.
  hammer_dump "facts.p".
  Unset Hammer LocalFacts.
  hammer_dump "nofacts.p".
  Set Hammer LocalFacts.
  Unset Hammer AppliedTyping.
  hammer_dump "noapplied.p".
  Set Hammer AppliedTyping.
Abort.

Goal forall t : tyidx R r 1, False.
Proof.
  intros t.
  hammer_dump "tyidx.p".
Abort.

Goal forall n (h : huge (S n)) (g : ev (S (S n))), False.
Proof.
  intros n h g.
  hammer_dump "huge.p".
Abort.

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Redirect "spec_transl.d/guards_ev" Hammer_transl "ev".
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Redirect "spec_transl.d/closure_vec" Hammer_transl "vec".
Unset Hammer ClosureGuards.

Unset Hammer InversionSimplification.
Hammer_cleanup.
Redirect "spec_transl.d/unsimpl_tagged" Hammer_transl "tagged".
Set Hammer InversionSimplification.

Unset Hammer AppliedTyping.
Hammer_cleanup.
Redirect "spec_transl.d/unapplied_S" Hammer_transl "S".
Redirect "spec_transl.d/unapplied_fb" Hammer_transl "fb".
Set Hammer AppliedTyping.

Unset Hammer MutualFixpoints.
Hammer_cleanup.
Redirect "spec_transl.d/unmutual_even" Hammer_transl "even".
Set Hammer MutualFixpoints.

Unset Hammer IndexTerms.
Hammer_cleanup.
Redirect "spec_transl.d/unindexed_app3" Hammer_transl "app3".
Set Hammer IndexTerms.

Set Hammer MembershipBridge.
Hammer_cleanup.
Redirect "spec_transl.d/bridge_q_bool" Hammer_transl "q_bool".
Redirect "spec_transl.d/bridge_q_empty" Hammer_transl "q_empty".
(* The guard at codes is its membership atom, which multiplies no clauses:
   the guard at bool stays expanded. *)
Parameter fcb : codes -> bool -> nat.
Axiom fcb_ax : forall (x : codes) (b : bool), fcb x b = 0.
Redirect "spec_transl.d/bridge_fcb_ax" Hammer_transl "fcb_ax".
Unset Hammer MembershipBridge.

Set Hammer PredicatePatternRules.
Hammer_cleanup.
Redirect "spec_transl.d/rules_ev" Hammer_transl "ev".
Redirect "spec_transl.d/rules_at_refl" Hammer_transl "at_refl".
Redirect "spec_transl.d/rules_huge" Hammer_transl "huge".
Goal forall n (h : ev (S (S n))), ev n.
Proof.
  hammer_dump "rules16.p".
  Set Hammer Predictions 128.
  hammer_dump "rules128.p".
  Set Hammer Predictions 16.
Abort.
Unset Hammer PredicatePatternRules.

Set Hammer DataPatternRules.
Hammer_cleanup.
Redirect "spec_transl.d/drules_vec" Hammer_transl "vec".
Redirect "spec_transl.d/drules_fin" Hammer_transl "fin".
Unset Hammer DataPatternRules.

(* The guard of Lt reaches Lt again through the variable of a let: the
   guard of z is the membership atom of Lt, whose definition is recursive. *)
Inductive Lt : Set := lt0 : Lt
| lt1 : (let T := Lt in exists _ : T, True) -> Lt.
Goal forall z : Lt, z = z.
Proof.
  hammer_dump "lt.p".
Abort.

(* The arity of SJ is a definition outside the known ones. *)
Module Private_K. Definition rel := nat -> nat -> Prop. End Private_K.
Inductive SJ : Private_K.rel :=
| sj : SJ 0 1
| sj2 : forall n m, SJ n m -> SJ (S n) m.
Goal forall n, SJ n 1 -> SJ (S n) 1.
Proof.
  intros n h.
  hammer_dump "sj.p".
Abort.

(* The guard of Grow n meets Grow (S n) in a payload: the typing of gr is
   the membership atom of Grow 0, whose definition states the atom of
   Grow 1. *)
Inductive Grow (n : nat) : Set :=
| grow0 : Grow n
| grow1 : (exists _ : Grow (S n), True) -> Grow n.
Parameter gr : Grow 0.
Hammer_dump_transl "gr" "gr.p".

(* Under ClosureGuards the guard of the proof in the equation of kx_n at kx1
   is its proposition. *)
Inductive Kx : Set := kx0 : Kx | kx1 : forall n : nat, (exists m, m = n) -> Kx.
Definition kx_n (k : Kx) : nat := match k with kx0 => 0 | kx1 n _ => n end.
Set Hammer ClosureGuards.
Hammer_dump_transl "kx_n" "closure_kx_n.p".
Unset Hammer ClosureGuards.
Hammer_cleanup.

(* The guards at an enumeration of ten constants are its membership atom;
   the guard at one of three constants is expanded in place. *)
Parameter fc : codes -> codes -> nat.
Axiom fc_ax : forall x y : codes, fc x y = 0.
Inductive three : Set := th0 | th1 | th2.
Parameter ft : three -> nat.
Axiom ft_ax : forall x : three, ft x = 0.
Redirect "spec_transl.d/d_fc_ax" Hammer_transl "fc_ax".
Redirect "spec_transl.d/d_ft_ax" Hammer_transl "ft_ax".

(* The membership atom of Wr at a large parameter has a definition, which
   states the one of codes its payload mentions. *)
Inductive Wr (A : Type) : Set :=
| wr0 : Wr A
| wr1 : (exists _ : codes, True) -> Wr A.
Parameter wr_big :
  Wr (nat * nat * nat * nat * nat * nat * nat * nat * nat * nat * nat * bool).
Hammer_cleanup.
Hammer_dump_transl "wr_big" "wr_big.p".

(* The definition of the enumeration Hf states the lift of nat -> Hf, which
   states the atom of Hf.  The guard of sc_ax, whose payload has that lift,
   is stated the same way whether or not the lift was built before. *)
Inductive Hf : Set := hf0 | hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7
| hf8 : (exists _ : nat -> Hf, True) -> Hf.
Parameter hf : Hf.
Inductive Sc : Set := sc : forall h : nat -> Hf, h 0 = hf0 -> Sc.
Axiom sc_ax : forall s : Sc, s = s.
Hammer_dump_transl "sc_ax" "sc_fresh.p".
Hammer_cleanup.
Hammer_dump_transl "hf" "hf.p".
Hammer_dump_transl "sc_ax" "sc_after.p".
