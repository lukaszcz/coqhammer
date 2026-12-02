(* The rules of data families at the patterns of their covers, which Hammer
   DataPatternRules adds after the generic inverse as
   $_inversion_<family>$<n>, n the ordinal of the leaf.  The file prints
   whether the switch is set before anything is translated, then the
   declarations with it set, as the first translation of the process; with
   it unset; set again; with Hammer InversionGuardOmission unset; and with
   Hammer ClosureGuards set.  It prints the covers of the families whose
   leaves are skipped or not split, with the reasons, and of vec and fin in
   both charging modes; it counts the covers that dumps compute
   (Hammer_spec_stats) under each switch alone; it dumps a goal over vec
   with and without an unrelated hypothesis at two numbers of predictions,
   and the closure of vec; and it dumps goals over families at proposition
   instances of their parameters, with the switch unset and set, and a goal
   over the families with proof fields and dnd, with the switch unset and
   set, in both guard settings.  The output is split at the lines
   "pattern_rules: <part>" the file prints; check-pattern-rules-data.sh
   compares the rules with pattern_rules_data.expected and asserts on the
   output and on the dumped problems.  The translation keeps its caches
   across commands, so each change of a setting is followed by
   Hammer_cleanup. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* A proof field: the payload 0 <= n is a conjunct of the rule at S(k), and
   the spine pvS(k, u) has no slot for it. *)
Inductive pv : nat -> Type :=
| pv0 : pv 0
| pvS : forall n, 0 <= n -> pv n -> pv (S n).

(* Occurrences of the family in the type of a field that its guard is no
   typing atom of: nested in a list, under a binder, and in the type of a
   function over every index, which the translation lifts. *)
Set Warnings "-register-all".
Inductive tree (A : Type) : nat -> Type :=
| leaf : tree A 0
| node : forall n, list (tree A n) -> tree A (S n).
Inductive fan (A : Type) : nat -> Type :=
| fan0 : A -> fan A 0
| fanS : forall n, (nat -> fan A n) -> fan A (S n).
Inductive fan_all (A : Type) : nat -> Type :=
| fan_all0 : fan_all A 0
| fan_allS : forall n, (forall k, fan_all A k) -> fan_all A (S n).

(* A recursive occurrence whose indices grow: the field of gS at S(k) is
   at S(S(k)). *)
Inductive grow : nat -> Type :=
| g0 : grow 0
| gS : forall n, grow (S (S n)) -> grow (S n).

(* Indexed by a type only, and by a type and a number: no split at a type,
   and rules at the number that state the equation of the type. *)
Inductive tyd : Type -> Type :=
| td1 : nat -> tyd nat
| td2 : bool -> tyd bool.
Inductive tyt : Type -> nat -> Type :=
| tt0 : nat -> tyt nat 0
| tt1 : forall n, bool -> tyt bool (S n).

(* A data family in a mutual block with a Prop-sorted one. *)
Inductive dm : nat -> Type :=
| dm0 : dm 0
| dmS : forall n, pm n -> dm (S n)
with pm : nat -> Prop :=
| pm0 : pm 0
| pmS : forall n, dm n -> pm (S n).

(* Families that have no cover: a subset and an enumeration. *)
Inductive pos : nat -> Type := mkpos : forall n, n > 0 -> pos (S n).
Inductive col : nat -> Type := red : col 0 | blue : col 1.

(* An index of a type with a function parameter: the leaf below the split
   of the pair states a lift that the translation of the family does not,
   and has no rule. *)
Inductive dnd : dpair nat (fun _ => nat) -> Type :=
| dod : forall n, nat -> dnd (dp nat (fun _ => nat) 0 n).

(* The constructor wrap of box has a field of its parameter's type, a
   proof where the parameter is a proposition.  W instantiates its type
   index with nat and with a proposition, at which the translation renders
   wrap with and without that field: the mask of wrap A y is not the same
   at every instance of the index A, so W is not split.  Wf, Wi and Wd do
   the same through a field of type nat -> A, id A and id64 A, which
   unfolds in more steps than the head reduction takes and is read as a
   term that mentions A, Wp through a field of
   type forall n, P n, with P varying, and Wm through a field whose type
   is a match on its index b.  The field of wrapl, of type list A, and
   that of wraps, a type, are data at every instance, and Wl and Ws are
   split.  H is split at the declaration's parameter A, at which every
   spine of its inverse is read.  The parts that translate the families
   leave out Wf, whose generic inverse binds a variable of a name refreshed
   twice, which the comparison of the parts does not renumber; its cover
   and the goal at a proposition below check it. *)
Inductive box (A : Type) : Type := wrap : A -> box A | nobox : box A.
Inductive W : forall A : Type, box A -> Type :=
| w1 : forall n : nat, W nat (wrap nat n)
| w2 : forall (P : Prop) (p : P), W P (wrap P p)
| w3 : forall A, W A (nobox A).
Inductive boxf (A : Type) : Type :=
  wrapf : (nat -> A) -> boxf A | noboxf : boxf A.
Inductive Wf : forall A : Type, boxf A -> Type :=
| wf1 : forall g : nat -> nat, Wf nat (wrapf nat g)
| wf2 : forall (P : Prop) (p : nat -> P), Wf P (wrapf P p)
| wf3 : forall A, Wf A (noboxf A).
Inductive boxi (A : Type) : Type := wrapi : id A -> boxi A | noboxi : boxi A.
Inductive Wi : forall A : Type, boxi A -> Type :=
| wi1 : forall n : nat, Wi nat (wrapi nat n)
| wi2 : forall (P : Prop) (p : P), Wi P (wrapi P p)
| wi3 : forall A, Wi A (noboxi A).
Definition id4 (A : Type) : Type := id (id (id (id A))).
Definition id16 (A : Type) : Type := id4 (id4 (id4 (id4 A))).
Definition id64 (A : Type) : Type := id16 (id16 (id16 (id16 A))).
Inductive boxd (A : Type) : Type :=
  wrapd : id64 A -> boxd A | noboxd : boxd A.
Inductive Wd : forall A : Type, boxd A -> Type :=
| wd1 : forall n : nat, Wd nat (wrapd nat n)
| wd2 : forall (P : Prop) (p : P), Wd P (wrapd P p)
| wd3 : forall A, Wd A (noboxd A).
Inductive boxp (P : nat -> Type) : Type :=
  wrapp : (forall n, P n) -> boxp P | noboxp : boxp P.
Inductive Wp : forall P : nat -> Type, boxp P -> Type :=
| wp1 : forall P (f : forall n, P n), Wp P (wrapp P f)
| wp3 : forall P, Wp P (noboxp P).
Inductive boxm (b : bool) : Type :=
  wrapm : (if b return Type then True else nat) -> boxm b | noboxm : boxm b.
Inductive Wm : forall b : bool, boxm b -> Type :=
| wm1 : forall (b : bool) (y : if b return Type then True else nat),
    Wm b (wrapm b y)
| wm3 : forall b, Wm b (noboxm b).
Inductive boxl (A : Type) : Type := wrapl : list A -> boxl A | noboxl : boxl A.
Inductive Wl : forall A : Type, boxl A -> Type :=
| wl1 : forall A (l : list A), Wl A (wrapl A l)
| wl3 : forall A, Wl A (noboxl A).
Inductive boxs (A : Type) : Type := wraps : Type -> boxs A | noboxs : boxs A.
Inductive Ws : forall A : Type, boxs A -> Type :=
| ws1 : forall A (T : Type), Ws A (wraps A T)
| ws3 : forall A, Ws A (noboxs A).
Inductive H (A : Type) : box A -> Type :=
| h1 : forall a, nat -> H A (wrap A a)
| h2 : nat -> H A (nobox A).

(* Families whose constructor the translation renders at a data instance
   and at a proposition instance of the parameters: ds of D keeps the
   field of the parameter's type at both, the proof I at True, and mk of
   indexed keeps its index at nat and drops it at True. *)
Inductive D (A : Type) : nat -> Type := ds : A -> nat -> D A 1.
Inductive indexed (A : Set) : A -> Set := mk : forall x : A, indexed A x.

(* Proof fields of the split constructor.  Where the guards are stated
   the proof is a premise of the rules below the split: the rule of dg at
   tg1 n O states n > 0 before its atom, and where they are omitted, a
   conjunct.  Dtb is indexed by a type with a Prop-sorted field followed by
   a proof of it. *)
Inductive tg : Type := tg1 : forall n, n > 0 -> nat -> tg | tg2 : tg.
Inductive dg : tg -> Type :=
| dg1 : forall n p, dg (tg1 n p 0)
| dg2 : dg tg2.
Inductive tyb : Type :=
| tyb1 : Type -> tyb
| tyb2 : forall Q : Prop, Q -> nat -> tyb.
Inductive Dtb : tyb -> Type :=
| dtb1 : forall Q q, Dtb (tyb2 Q q 0)
| dtb2 : Dtb (tyb1 nat).

Test Hammer DataPatternRules.

Set Hammer DataPatternRules.
Goal True. idtac "pattern_rules: fresh". exact I. Qed.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "pv".
Hammer_transl "tree".
Hammer_transl "fan".
Hammer_transl "fan_all".
Hammer_transl "grow".
Hammer_transl "tyd".
Hammer_transl "tyt".
Hammer_transl "dm".
Hammer_transl "pm".
Hammer_transl "pos".
Hammer_transl "col".
Hammer_transl "dnd".
Hammer_transl "W".
Hammer_transl "Wi".
Hammer_transl "Wp".
Hammer_transl "Wm".
Hammer_transl "Wl".
Hammer_transl "Ws".
Hammer_transl "H".
Hammer_transl "D".
Hammer_transl "indexed".
Hammer_transl "ev".
Hammer_transl "dg".
Hammer_transl "Dtb".
Hammer_transl "Wd".

Unset Hammer DataPatternRules.
Hammer_cleanup.
Goal True. idtac "pattern_rules: off". exact I. Qed.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "pv".
Hammer_transl "tree".
Hammer_transl "fan".
Hammer_transl "fan_all".
Hammer_transl "grow".
Hammer_transl "tyd".
Hammer_transl "tyt".
Hammer_transl "dm".
Hammer_transl "pm".
Hammer_transl "pos".
Hammer_transl "col".
Hammer_transl "dnd".
Hammer_transl "W".
Hammer_transl "Wi".
Hammer_transl "Wp".
Hammer_transl "Wm".
Hammer_transl "Wl".
Hammer_transl "Ws".
Hammer_transl "H".
Hammer_transl "D".
Hammer_transl "indexed".
Hammer_transl "ev".
Hammer_transl "dg".
Hammer_transl "Dtb".
Hammer_transl "Wd".

Set Hammer DataPatternRules.
Hammer_cleanup.
Goal True. idtac "pattern_rules: on". exact I. Qed.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "pv".
Hammer_transl "tree".
Hammer_transl "fan".
Hammer_transl "fan_all".
Hammer_transl "grow".
Hammer_transl "tyd".
Hammer_transl "tyt".
Hammer_transl "dm".
Hammer_transl "pm".
Hammer_transl "pos".
Hammer_transl "col".
Hammer_transl "dnd".
Hammer_transl "W".
Hammer_transl "Wi".
Hammer_transl "Wp".
Hammer_transl "Wm".
Hammer_transl "Wl".
Hammer_transl "Ws".
Hammer_transl "H".
Hammer_transl "D".
Hammer_transl "indexed".
Hammer_transl "ev".
Hammer_transl "dg".
Hammer_transl "Dtb".
Hammer_transl "Wd".

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal True. idtac "pattern_rules: guarded". exact I. Qed.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "dg".
Hammer_transl "Dtb".
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True. idtac "pattern_rules: closure". exact I. Qed.
Hammer_transl "vec".
Hammer_transl "fin".
Hammer_transl "dg".
Hammer_transl "Dtb".
Unset Hammer ClosureGuards.

(* Why the leaves of tree, fan, fan_all, grow, dnd and D have no rule, and
   why W, Wf, Wi, Wd, Wp, Wm, tyd, pos, col and indexed have none. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: skipped". exact I. Qed.
Hammer_spec_cover "tree".
Hammer_spec_cover "fan".
Hammer_spec_cover "fan_all".
Hammer_spec_cover "grow".
Hammer_spec_cover "dnd".
Hammer_spec_cover "D".
Hammer_spec_cover "W".
Hammer_spec_cover "Wf".
Hammer_spec_cover "Wi".
Hammer_spec_cover "Wd".
Hammer_spec_cover "Wp".
Hammer_spec_cover "Wm".
Hammer_spec_cover "tyd".
Hammer_spec_cover "pos".
Hammer_spec_cover "col".
Hammer_spec_cover "indexed".

(* The covers of vec and fin in both charging modes. *)
Hammer_cleanup.
Goal True. idtac "pattern_rules: conservative". exact I. Qed.
Hammer_spec_cover "vec".
Hammer_spec_cover "fin".
Hammer_spec_limits "charge_skipped" 0.
Hammer_cleanup.
Goal True. idtac "pattern_rules: emitted". exact I. Qed.
Hammer_spec_cover "vec".
Hammer_spec_cover "fin".
Hammer_spec_limits "charge_skipped" 1.

(* The covers that the translation of a problem computes: none for a goal
   over vec with the switch unset; none for the closure of ev with it set
   alone; one for the closure of vec with it set; and none for the closure
   of vec with Hammer PredicatePatternRules set alone. *)
Unset Hammer DataPatternRules.
Hammer_cleanup.
Goal True. idtac "pattern_rules: stats". exact I. Qed.
Hammer_spec_stats.
Goal forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. hammer_dump "data-rules-off.p". Abort.
Hammer_spec_stats.
Set Hammer DataPatternRules.
Hammer_cleanup.
Hammer_dump_transl "ev" "data-rules-ev.p".
Hammer_spec_stats.
Hammer_cleanup.
Hammer_dump_transl "vec" "data-rules-vec.p".
Hammer_spec_stats.
Unset Hammer DataPatternRules.
Set Hammer PredicatePatternRules.
Hammer_cleanup.
Hammer_dump_transl "vec" "data-rules-pred.p".
Hammer_spec_stats.
Unset Hammer PredicatePatternRules.

(* Families at a proposition instance of their parameters, with the
   switch unset and set: vec at a proposition, with a closed proof and with
   a proof named by a hypothesis in the slot of its parameter's type; W, Wf
   and Wi at a proposition; and D and indexed each at a data instance and
   at a proposition instance in one goal. *)
Hammer_cleanup.
Goal forall (a : nat) (w : vec (a = a) 1),
    w = vcons (a = a) 0 eq_refl (vnil (a = a)) -> w = w.
Proof. intros a w e. hammer_dump "data-rules-closed-off.p". Abort.
Goal forall (P : Prop) (n : nat) (w : vec P n) (p : P) (x : W P (wrap P p))
    (xf : Wf P (wrapf P (fun _ => p))) (xi : Wi P (wrapi P p)),
    vcons P n p w = vcons P n p w.
Proof. intros P n w p x xf xi. hammer_dump "data-rules-hyp-off.p". Abort.
Goal forall (k : nat) (d : D nat 1) (e : D True 1) (n : indexed nat 0)
    (p : indexed True I),
    d = ds nat k 0 -> e = ds True I k -> d = d /\ e = e /\ n = n /\ p = p.
Proof. intros k d e n p i j. hammer_dump "data-rules-mixed-off.p". Abort.
Set Hammer DataPatternRules.
Hammer_cleanup.
Goal forall (a : nat) (w : vec (a = a) 1),
    w = vcons (a = a) 0 eq_refl (vnil (a = a)) -> w = w.
Proof. intros a w e. hammer_dump "data-rules-closed-on.p". Abort.
Goal forall (P : Prop) (n : nat) (w : vec P n) (p : P) (x : W P (wrap P p))
    (xf : Wf P (wrapf P (fun _ => p))) (xi : Wi P (wrapi P p)),
    vcons P n p w = vcons P n p w.
Proof. intros P n w p x xf xi. hammer_dump "data-rules-hyp-on.p". Abort.
Goal forall (k : nat) (d : D nat 1) (e : D True 1) (n : indexed nat 0)
    (p : indexed True I),
    d = ds nat k 0 -> e = ds True I k -> d = d /\ e = e /\ n = n /\ p = p.
Proof. intros k d e n p i j. hammer_dump "data-rules-mixed-on.p". Abort.

(* The rules of vec do not depend on what else the problem holds: a goal
   over vec with and without an unrelated hypothesis, at 16 and at 256
   predictions, whose premises hold the declaration of nat, and the
   closure of vec, which does not. *)
Hammer_cleanup.
Goal forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. hammer_dump "data-rules-16.p". Abort.
Goal forall A n (v : vec A (S n)), (forall b : bool, negb (negb b) = b) ->
    exists x t, v = vcons A n x t.
Proof. intros A n v e. hammer_dump "data-rules-16-extra.p". Abort.
Set Hammer Predictions 256.
Goal forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof. intros A n v. hammer_dump "data-rules-256.p". Abort.
Goal forall A n (v : vec A (S n)), (forall b : bool, negb (negb b) = b) ->
    exists x t, v = vcons A n x t.
Proof. intros A n v e. hammer_dump "data-rules-256-extra.p". Abort.
Unset Hammer DataPatternRules.

(* The problems of a goal over the families with proof fields and over
   dnd, whose leaf is side, with the switch unset and set, with the guards
   omitted and stated. *)
Notation over_families :=
  (forall t y d (u : dg t) (v : Dtb y) (w : dnd d), u = u /\ v = v /\ w = w).
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "data-rules-goal-off.p". Abort.
Set Hammer DataPatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "data-rules-goal-on.p". Abort.
Unset Hammer InversionGuardOmission.
Unset Hammer DataPatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "data-rules-goal-guarded-off.p". Abort.
Set Hammer DataPatternRules.
Hammer_cleanup.
Goal over_families.
Proof. intros. hammer_dump "data-rules-goal-guarded-on.p". Abort.
Set Hammer InversionGuardOmission.
Unset Hammer DataPatternRules.
