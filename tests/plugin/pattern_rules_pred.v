(* The rules of Prop-sorted families at the patterns of their covers, which
   Hammer PredicatePatternRules adds after the generic inverse as
   $_inversion_<family>$<n>, n the ordinal of the leaf.  The file prints
   whether the switch is set before anything is translated, then the
   declarations with it set, as the first translation of the process; with
   it unset; set again; with Hammer InversionGuardOmission unset; and with
   Hammer ClosureGuards set.  It prints the covers of the families whose
   leaves are skipped, with the reasons, and of pd, whose rules rest on
   dependent injectivity; the covers of Side, and the rules
   of Side and Up, at a lowered size allowance in both charging modes, and
   the covers of ev in both; it counts the covers that dumps compute
   (Hammer_spec_stats); and it dumps the problems of a goal over ev with
   and without an unrelated hypothesis at two numbers of predictions, and
   the closure of ev alone.  The output is split at the lines
   "pattern_rules: <part>" the file prints; check-pattern-rules-pred.sh
   compares the rules with pattern_rules_pred.expected and asserts on the
   output and on the dumped problems.  The translation keeps its caches
   across commands, so each change of a setting is followed by
   Hammer_cleanup. *)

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

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal True. idtac "pattern_rules: guarded". exact I. Qed.
Hammer_transl "ev".
Hammer_transl "lastp".
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True. idtac "pattern_rules: closure". exact I. Qed.
Hammer_transl "ev".
Unset Hammer ClosureGuards.

(* Why the leaves of stepv, stk, fw, the mutual block and ond have no
   rule. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: skipped". exact I. Qed.
Hammer_spec_cover "stepv".
Hammer_spec_cover "stk".
Hammer_spec_cover "fw".
Hammer_spec_cover "Up".
Hammer_spec_cover "Side".
Hammer_spec_cover "ond".

(* The rules of pd rest on dependent injectivity, and are emitted. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: dependent". exact I. Qed.
Hammer_spec_cover "pd".

(* At the size allowance of once the inverse, the split of Side, charged
   with both its leaves, is refused in the conservative mode and admitted
   when only the rule at O, the one emitted, is charged; the cover of ev is
   the same in both modes at the default allowance. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: conservative". exact I. Qed.
Hammer_spec_cover "ev".
Hammer_spec_limits "family_size_factor" 1.
Hammer_cleanup.
Hammer_spec_cover "Side".
Hammer_spec_cover "Up".
Hammer_cleanup.
Hammer_transl "Side".
Hammer_transl "Up".
Hammer_spec_limits "family_size_factor" 4.
Hammer_spec_limits "charge_skipped" 0.
Hammer_cleanup.
Goal True. idtac "pattern_rules: emitted". exact I. Qed.
Hammer_spec_cover "ev".
Hammer_spec_limits "family_size_factor" 1.
Hammer_cleanup.
Hammer_spec_cover "Side".
Hammer_spec_cover "Up".
Hammer_cleanup.
Hammer_transl "Side".
Hammer_transl "Up".
Hammer_spec_limits "family_size_factor" 4.
Hammer_spec_limits "charge_skipped" 1.

(* The covers that the translation of a problem computes: none with the
   switch unset; with it set, none for the closure of a data family or of
   a family with no index, and one for the closure of ev. *)
Unset Hammer PredicatePatternRules.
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
