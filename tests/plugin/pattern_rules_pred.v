(* The rules of Prop-sorted families at the patterns of their covers, which
   Hammer PredicatePatternRules adds after the generic inverse as
   $_inversion_<family>$<n>, n the ordinal of the leaf.  The file prints
   whether the switch is set before anything is translated, then the
   declarations with it set, as the first translation of the process; with
   it unset; set again; with Hammer InversionGuardOmission unset; and with
   Hammer ClosureGuards set.  It prints the cover of Ptl with the guards
   stated, whose leaves are side; the cover of lb computed first and after
   other families; the covers of the families whose leaves are skipped,
   with the reasons, and of pd, whose rules rest on dependent injectivity;
   the covers of Side and Up, and their rules, at a lowered size allowance;
   it counts the covers that dumps compute (Hammer_spec_stats); it dumps
   the problems of a goal over ev with and without an unrelated hypothesis
   at two numbers of predictions, and the closure of ev alone; and it dumps
   the problems of a goal over the families with proof fields, membership
   bridges and side leaves with the switch unset and set, in both guard
   settings.  The output is split at the lines "pattern_rules: <part>" the
   file prints; check-pattern-rules-pred.sh compares the rules with
   pattern_rules_pred.expected and asserts on the output and on the dumped
   problems.  The translation keeps its caches across commands, so each
   change of a setting is followed by Hammer_cleanup.  The covers of lb
   and the problems of the goal over the families are made at the default
   of Hammer MembershipBridge, which is unset, and again with it set. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* A predicate at a type parameter and a predicate parameter, with an index
   at the type parameter and one at lists of it: no rule at nil states an
   outer guard, and the rules at cons hold the guards of their fields. *)
Inductive lastp (A : Type) (P : A -> Prop) : A -> list A -> Prop :=
| lp1 : forall x, P x -> lastp A P x (cons x nil)
| lp2 : forall x y l, lastp A P x l -> lastp A P x (cons y l).

(* A mutual block whose inverses grow the indices: the rule of Up at S(x)
   states Side x (S (S y)), and that of Side at S(y) states
   Up (S (S x)) y; neither is emitted, the rules at O are. *)
Inductive Up : nat -> nat -> Prop :=
| upz : forall y, Up O y
| upc : forall x y, Side x (S (S y)) -> Up (S x) y
with Side : nat -> nat -> Prop :=
| sidec : forall x y, Up (S (S x)) y -> Side x (S y).

(* A witness of the recursive premise that the index does not determine:
   the rule at S(n) states fw m for a fresh m, and is not emitted. *)
Inductive fw : nat -> Prop :=
| fw0 : fw 0
| fwS : forall n m, fw m -> fw (S n).

(* Indices that are not constructor terms: S n + m reduces to S (n + m),
   so the rule at O is emitted, and at S(k) k = n + m is left and no
   constructor is eliminated; the indices of stk do not reduce at all. *)
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).
Inductive stk : nat -> nat -> Prop :=
| sk : forall n m, stk (n * m) (n + m).

(* An index of a type with a function parameter: the leaf below the split
   of the pair states a lift that the translation of the family does not,
   and has no rule. *)
Inductive ond : dpair nat (fun _ => nat) -> Prop :=
| od : forall n, ond (dp nat (fun _ => nat) 0 n).

(* A Prop-sorted family with no index, which has no cover. *)
Inductive noidx (n : nat) : Prop := ni : n = n -> noidx n.

(* An index of a type whose constructor has a dependent field: the rules of
   pd at ds O v and at ds (S k) v decompose ds, and state v = vn and
   v = vc k w, by the injectivity of ds at its dependent field; both are
   emitted. *)
Inductive vv : nat -> Type :=
| vn : vv 0
| vc : forall n, vv n -> vv (S n).
Inductive dsig : Type := ds : forall n : nat, vv n -> dsig.
Inductive pd : dsig -> Prop :=
| pd1 : forall n v, pd (ds (S n) (vc n v))
| pd2 : pd (ds 0 vn).

(* Proof fields of the split constructor.  Where the guards are stated
   the proof is a premise of the rules below the split: the rule of pg at
   tg1 n (S k) states n > 0 before its atom, and at tg1 n O, where pg1
   survives, it says nothing; where they are omitted, n > 0 is a conjunct
   of the rule at tg1 n O.  Itb is indexed by a type with a Prop-sorted
   field followed by a proof of it, and pq by one with a field typed over
   an earlier proof field. *)
Inductive tg : Type := tg1 : forall n, n > 0 -> nat -> tg | tg2 : tg.
Inductive pg : tg -> Prop :=
| pg1 : forall n p, pg (tg1 n p 0)
| pg2 : pg tg2.
Inductive tyb : Type :=
| tyb1 : Type -> tyb
| tyb2 : forall Q : Prop, Q -> nat -> tyb.
Inductive Itb : tyb -> Prop :=
| itb1 : forall Q q, Itb (tyb2 Q q 0)
| itb2 : Itb (tyb1 nat)
| itb3 : forall Q q n, Itb (tyb2 Q q n) -> Itb (tyb2 Q q (S n)).
Inductive tq : Type := tq1 : forall n (p : n > 0), p = p -> nat -> tq | tq2.
Inductive pq : tq -> Prop :=
| pq1 : forall n p e, pq (tq1 n p e 0)
| pq2 : pq tq2.

(* Indices of types that have a membership bridge: their leaves have rules,
   and with Hammer MembershipBridge set the translation of the family states
   the bridges that those of the leaves state. *)
Inductive lb : list bool -> Prop :=
| lb1 : lb nil
| lb2 : forall l, lb l -> lb (cons true l).
Inductive ob : option bool -> Prop :=
| ob1 : ob None
| ob2 : ob (Some true).
Inductive nb : nat * bool -> Prop :=
| nb1 : forall n, nb (S n, true)
| nb2 : nb (0, false).
Inductive lu : list unit -> Prop :=
| lu1 : lu nil
| lu2 : forall l, lu l -> lu (cons tt l).

(* A side node above leaves that state nothing of their own: where the
   guards are stated, the guard of the field of tl1 states the lift of a
   function, which the translation of Ptl does not, and the leaves below
   the split of the number are side as the node is. *)
Inductive tl : Type := tl1 : dpair nat (fun _ => nat) -> nat -> tl | tl2.
Inductive Ptl : tl -> Prop :=
| ptl1 : forall d, Ptl (tl1 d 0)
| ptl2 : Ptl tl2.

(* A second index whose type mentions the first: where the guards are
   stated, the rule of Gv at S(k) holds the guard of w at wrapn (S k),
   its type with the split of n substituted, and w is not split there. *)
Inductive wrapn (n : nat) : Set := wn : nat -> wrapn n | wn2 : wrapn n.
Inductive Gv : forall n : nat, wrapn n -> Prop :=
| gv0 : Gv 0 (wn2 0)
| gvS : forall n w, n > 0 -> Gv (S n) w.

(* A coinductive family: its rule at S(S(n)) would state cev n, and its
   recursion is not a descent; it is not emitted. *)
CoInductive cev : nat -> Prop :=
| cev0 : cev 0
| cevSS : forall n, cev n -> cev (S (S n)).

Test Hammer PredicatePatternRules.

Set Hammer PredicatePatternRules.
Goal True. idtac "pattern_rules: fresh". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "lastp".
Hammer_transl "Up".
Hammer_transl "Side".
Hammer_transl "fw".
Hammer_transl "stepv".
Hammer_transl "stk".
Hammer_transl "ond".
Hammer_transl "pd".
Hammer_transl "noidx".
Hammer_transl "vec".
Hammer_transl "pg".
Hammer_transl "Itb".
Hammer_transl "pq".
Hammer_transl "lb".
Hammer_transl "ob".
Hammer_transl "nb".
Hammer_transl "lu".
Hammer_transl "Ptl".

Unset Hammer PredicatePatternRules.
Hammer_cleanup.
Goal True. idtac "pattern_rules: off". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "lastp".
Hammer_transl "Up".
Hammer_transl "Side".
Hammer_transl "fw".
Hammer_transl "stepv".
Hammer_transl "stk".
Hammer_transl "ond".
Hammer_transl "pd".
Hammer_transl "noidx".
Hammer_transl "vec".
Hammer_transl "pg".
Hammer_transl "Itb".
Hammer_transl "pq".
Hammer_transl "lb".
Hammer_transl "ob".
Hammer_transl "nb".
Hammer_transl "lu".
Hammer_transl "Ptl".

Set Hammer PredicatePatternRules.
Hammer_cleanup.
Goal True. idtac "pattern_rules: on". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "lastp".
Hammer_transl "Up".
Hammer_transl "Side".
Hammer_transl "fw".
Hammer_transl "stepv".
Hammer_transl "stk".
Hammer_transl "ond".
Hammer_transl "pd".
Hammer_transl "noidx".
Hammer_transl "vec".
Hammer_transl "pg".
Hammer_transl "Itb".
Hammer_transl "pq".
Hammer_transl "lb".
Hammer_transl "ob".
Hammer_transl "nb".
Hammer_transl "lu".
Hammer_transl "Ptl".

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal True. idtac "pattern_rules: guarded". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "lastp".
Hammer_transl "pg".
Hammer_transl "Itb".
Hammer_transl "pq".
Hammer_transl "Ptl".
Hammer_transl "Gv".
Goal True. idtac "pattern_rules: inherited". exact I. Qed.
Hammer_spec_cover "Ptl".
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True. idtac "pattern_rules: closure". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "pg".
Hammer_transl "Itb".
Hammer_transl "pq".
Unset Hammer ClosureGuards.

(* Why the leaves of stepv, stk, fw, the mutual block, ond and cev have no
   rule. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: skipped". exact I. Qed.
Hammer_spec_cover "stepv".
Hammer_spec_cover "stk".
Hammer_spec_cover "fw".
Hammer_spec_cover "Up".
Hammer_spec_cover "Side".
Hammer_spec_cover "ond".
Hammer_spec_cover "cev".

(* The cover of lb computed first and after the families over other types
   with a membership bridge, at the default and with Hammer
   MembershipBridge set. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: cold". exact I. Qed.
Hammer_spec_cover "lb".
Hammer_cleanup.
Goal True. idtac "pattern_rules: warm". exact I. Qed.
Hammer_transl "ob".
Hammer_transl "nb".
Hammer_transl "lu".
Hammer_spec_cover "lb".
Set Hammer MembershipBridge.
Hammer_cleanup.
Goal True. idtac "pattern_rules: cold-bridge". exact I. Qed.
Hammer_spec_cover "lb".
Hammer_cleanup.
Goal True. idtac "pattern_rules: warm-bridge". exact I. Qed.
Hammer_transl "ob".
Hammer_transl "nb".
Hammer_transl "lu".
Hammer_spec_cover "lb".
Unset Hammer MembershipBridge.

(* The rules of pd rest on dependent injectivity, and are emitted. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: dependent". exact I. Qed.
Hammer_spec_cover "pd".

(* At the size allowance of once the inverse, the split of Side, charged
   with both its leaves, is refused; Up is split. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: allowance". exact I. Qed.
Hammer_spec_limits "family_size_factor" 1.
Hammer_cleanup.
Hammer_spec_cover "Side".
Hammer_spec_cover "Up".
Hammer_cleanup.
Hammer_transl "Side".
Hammer_transl "Up".
Hammer_spec_limits "family_size_factor" 4.

(* The covers that the translation of a problem computes: none with the
   switch unset; with it set, none for the closure of a data family or of
   a family with no index, and one for the closure of ev.  They are
   counted with Hammer LocalFacts unset, since the subject of this part is
   the cover; the templates of the local facts, which Hammer_spec_stats
   counts too, are the subject of local_facts.v. *)
Unset Hammer PredicatePatternRules.
Unset Hammer LocalFacts.
Hammer_cleanup.
Goal True. idtac "pattern_rules: stats". exact I. Qed.
Hammer_spec_stats.
Goal forall n, ev (S (S n)) -> ev n.
Proof. intros n h. hammer_dump "pattern-rules-off.p". Abort.
Hammer_spec_stats.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Hammer_dump_transl "vec" "pattern-rules-vec.p".
Hammer_spec_stats.
Hammer_cleanup.
Hammer_dump_transl "noidx" "pattern-rules-noidx.p".
Hammer_spec_stats.
Hammer_cleanup.
Hammer_dump_transl "ev" "pattern-rules-ev.p".
Hammer_spec_stats.
Set Hammer LocalFacts.

(* The rules of ev do not depend on what else the problem holds: a goal
   over ev with and without an unrelated hypothesis, at 16 and at 256
   predictions, whose premises hold the declaration of nat, and the
   closure of ev, which does not. *)
Hammer_cleanup.
Goal forall n, ev (S (S n)) -> ev n.
Proof. intros n h. hammer_dump "pattern-rules-16.p". Abort.
Goal forall n, (forall b : bool, negb (negb b) = b) -> ev (S (S n)) -> ev n.
Proof. intros n e h. hammer_dump "pattern-rules-16-extra.p". Abort.
Set Hammer Predictions 256.
Goal forall n, ev (S (S n)) -> ev n.
Proof. intros n h. hammer_dump "pattern-rules-256.p". Abort.
Goal forall n, (forall b : bool, negb (negb b) = b) -> ev (S (S n)) -> ev n.
Proof. intros n e h. hammer_dump "pattern-rules-256-extra.p". Abort.
Unset Hammer PredicatePatternRules.

(* The problems of a goal over the families with proof fields, membership
   bridges and a side node, with the switch unset and set, with the guards
   omitted and stated, at the default and, named pattern-rules-goal-bridge-*,
   with Hammer MembershipBridge set. *)
Notation over_families :=
  (forall t y q z l o p u d,
     pg t -> Itb y -> pq q -> Ptl z -> lb l -> ob o -> nb p -> lu u ->
     ond d -> False).
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-off.p". Abort.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-on.p". Abort.
Unset Hammer InversionGuardOmission.
Unset Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-guarded-off.p". Abort.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-guarded-on.p". Abort.
Set Hammer InversionGuardOmission.
Unset Hammer PredicatePatternRules.
Set Hammer MembershipBridge.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-bridge-off.p". Abort.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-bridge-on.p". Abort.
Unset Hammer InversionGuardOmission.
Unset Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-bridge-guarded-off.p". Abort.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "pattern-rules-goal-bridge-guarded-on.p". Abort.
Set Hammer InversionGuardOmission.
Unset Hammer PredicatePatternRules.
Unset Hammer MembershipBridge.
