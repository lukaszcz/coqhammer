(* The evaluation hook hammer_hook in its modes, unintroduced and introduced,
   with no prover.  run-hook-modes.sh compiles this file once per
   configuration of the hook, each time in a directory of its own, which
   holds the run's coqhammer.opt, the ATP outputs it replays and what the
   hook writes; check-hook-modes.sh checks the runs.  The lemmas call the
   hook as the corpora do, directly after Proof., and the proof after the
   hook is the one for the goal as stated: in an introduced mode it goes
   through only if the hook restored the goal. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* The goal of the cores p01-*.out, which the hook's intros introduces as
   n and H. *)
Lemma p01 : forall n, ev (S (S n)) -> ev n.
Proof.
  hammer_hook "hook_modes" "p01".
  intros n h. inversion h. assumption.
Qed.

(* The goal of the cores g05-*.out, with x already in the context of the
   statement, so that the unintroduced replays find it; intros changes
   nothing here. *)
Lemma g05 (x : fin 0) : False.
Proof.
  hammer_hook "hook_modes" "g05".
  inversion x.
Qed.

(* The goals of the census, each with the counts check-hook-modes.sh
   asserts of it.  two is an indexed data family that classify does not
   report as CRegular, since its constructors carry no informative argument;
   tyidx has only a type index and pidx only a propositional one, so neither
   has an informative index position. *)

From Corelib Require Import ListDef.

Inductive two : nat -> Set :=
| two0 : two 0
| two1 : two 1.

Inductive Q (A : Type) (a : A) : Prop := q : Q A a.

Inductive tyidx : Type -> Prop := ti : tyidx nat.

Inductive pidx : True -> Prop := pi : pidx I.

(* A data hypothesis at a constructor index, with a compound type
   parameter. *)
Lemma cen_vec : forall (A : Type) (v : vec (list A) 0), v = v.
Proof.
  hammer_hook "hook_modes" "cen_vec".
  reflexivity.
Qed.

(* bool in term position, and as a binder's type, which does not count. *)
Goal forall b : bool, Q bool b.
Proof.
  hammer_hook "hook_modes" "cen_bool".
  constructor.
Qed.

(* A polymorphic predicate over a type variable. *)
Lemma cen_forall : forall (A : Type) (P : A -> Prop) (l : list A), Forall P l -> True.
Proof.
  hammer_hook "hook_modes" "cen_forall".
  trivial.
Qed.

(* The predicate at a compound type, which is no type variable. *)
Lemma cen_forall_compound :
  forall (A : Type) (P : list A -> Prop) (l : list (list A)), Forall P l -> True.
Proof.
  hammer_hook "hook_modes" "cen_forall_compound".
  trivial.
Qed.

(* A proposition as a type parameter; the equation is no predicate. *)
Lemma cen_proplist : forall (a : nat) (l : list (a = a)), l = l.
Proof.
  hammer_hook "hook_modes" "cen_proplist".
  reflexivity.
Qed.

(* Controls: an equation is no hypothesis in a family; a hypothesis at an
   index that is not constructor-headed; a data family that is not
   CRegular. *)
Lemma cen_eq : forall x y : nat, x = y -> y = x.
Proof.
  hammer_hook "hook_modes" "cen_eq".
  auto.
Qed.

Lemma cen_ev_var : forall n, ev n -> ev (S (S n)).
Proof.
  hammer_hook "hook_modes" "cen_ev_var".
  constructor; assumption.
Qed.

Lemma cen_two : forall n (h : two (S n)), h = h.
Proof.
  hammer_hook "hook_modes" "cen_two".
  reflexivity.
Qed.

(* An index that is constructor-headed only after head reduction. *)
Lemma cen_ev_add : forall n, ev (2 + n) -> ev n.
Proof.
  hammer_hook "hook_modes" "cen_ev_add".
  intros n h. inversion h. assumption.
Qed.

(* Families without an informative index position. *)
Lemma cen_noninformative : tyidx nat -> pidx I -> True.
Proof.
  hammer_hook "hook_modes" "cen_noninformative".
  trivial.
Qed.

(* A hook name that a shell would read otherwise, with a variable, a command
   substitution, a quote and an escape of echo: the result lines of the hook
   hold it as it is. *)
Lemma sh_name : True.
Proof.
  hammer_hook "hook_modes" "sh$HOME`id`""q\c".
  trivial.
Qed.

(* The options the hook fixes for its own work have, after the hook, the
   values the file set before it: in the rest of the proof, where a hammer
   call would read them; check-hook-modes.sh reads the values that Test
   prints. *)
Set Hammer Predictions 64.
Set Hammer PredictMethod "nbayes".
Unset Hammer FilterProgram.
Unset Hammer FilterClasses.
Unset Hammer FilterHurkens.
Set Hammer Blacklist.

Lemma opts_kept : True.
Proof.
  hammer_hook "hook_modes" "opts_kept".
  Test Hammer Predictions.
  Test Hammer PredictMethod.
  Test Hammer FilterProgram.
  Test Hammer FilterClasses.
  Test Hammer FilterHurkens.
  Test Hammer Blacklist.
  trivial.
Qed.

(* The defaults again, for the goals below. *)
Set Hammer Predictions 1024.
Set Hammer PredictMethod "knn".
Set Hammer FilterProgram.
Set Hammer FilterClasses.
Set Hammer FilterHurkens.

(* The second set of the census, which the translation gives with the
   pattern rules and the local facts switched on.  The cover of ev has
   three leaves below the root, at O, S O and S (S k), whose rules are
   emitted but the one at O, which says nothing. *)
Lemma cen_ev_rules : forall n, ev n -> True.
Proof.
  hammer_hook "hook_modes" "cen_ev_rules".
  trivial.
Qed.

(* A data hypothesis with a full local fact when intros makes it one. *)
Lemma cen_fin_fact : forall n (h : fin (S n)), True.
Proof.
  hammer_hook "hook_modes" "cen_fin_fact".
  trivial.
Qed.

(* A fixpoint block of two components, each a constant of its own. *)
Fixpoint even_b (n : nat) : bool :=
  match n with
  | 0 => true
  | S k => odd_b k
  end
with odd_b (n : nat) : bool :=
  match n with
  | 0 => false
  | S k => even_b k
  end.

Lemma cen_mutual : forall n, even_b n = even_b n.
Proof.
  hammer_hook "hook_modes" "cen_mutual".
  reflexivity.
Qed.

(* A field whose type is a function applied to a solved field: at
   S (S k) the rule of Kc solves n by S k and states the guard of x at
   Tn (S k), which Tn computes no further there.  At S O the rule says
   nothing, and the solution O of n there is not counted. *)
Definition Tn (n : nat) : Type := match n with 0 => bool | S _ => nat end.

Inductive Kc : nat -> Prop :=
| kc : forall n (x : Tn n), Kc (S n)
| kd : Kc 1.

Lemma cen_computed (k : nat) (h : Kc k) : True.
Proof.
  hammer_hook "hook_modes" "cen_computed".
  trivial.
Qed.

(* A cover whose work stops before its root is visited has the root alone,
   which is no leaf below the root. *)
Hammer_spec_limits "cover_work" 1.

Lemma cen_work : forall n, ev n -> True.
Proof.
  hammer_hook "hook_modes" "cen_work".
  trivial.
Qed.

Hammer_spec_limits "cover_work" 16384.

(* A census changes no problem of gen-atp after it in the process: the
   run census_trace writes each problem of the lemmas trace_* before and
   after a census, in trace/before and trace/after, and
   check-hook-modes.sh compares them.  The census sets Hammer
   PredicatePatternRules, DataPatternRules and LocalFacts and the charging
   mode of the covers for its own work, the emitted mode last.  At the
   size allowance of once the inverse, the cover of Side differs between
   the two charging modes.  So the problems of trace_default, where the
   file left the switches unset, show that the census restores the
   switches; those of trace_conservative, where the file set the switches
   and the conservative mode, that it restores the charging mode; and
   those of trace_switched, with the switches and the emitted mode, hold
   the rule of Side that only the emitted mode admits and the local facts.
   Setting a bound prints them all, the charging mode among them, which
   check-hook-modes.sh reads after each of the last two lemmas.  A census
   leaves the counts of Hammer_spec_stats too as they were: trace_switched
   prints them, and so takes them, before its first hook, after it and
   after its last, and the counts of the problem after the census are those
   of the problem before it. *)
Inductive Up : nat -> nat -> Prop :=
| upz : forall y, Up O y
| upc : forall x y, Side x (S (S y)) -> Up (S x) y
with Side : nat -> nat -> Prop :=
| sidec : forall x y, Up (S (S x)) y -> Side x (S y).

Local Set Warnings "-change-dir-deprecated".

Lemma trace_default (x y n : nat) (s : Side x y) (h : fin (S n)) : True.
Proof.
  Cd "trace/before". hammer_hook "hook_modes" "trace_default".
  Cd "../census". hammer_hook "hook_modes" "trace_default".
  Cd "../after". hammer_hook "hook_modes" "trace_default".
  Cd "../..".
  trivial.
Qed.

Set Hammer PredicatePatternRules.
Set Hammer DataPatternRules.
Set Hammer LocalFacts.
Hammer_spec_limits "family_size_factor" 1.
Hammer_spec_limits "charge_skipped" 0.

Lemma trace_switched (x y n : nat) (s : Side x y) (h : fin (S n)) : True.
Proof.
  Hammer_spec_stats.
  Cd "trace/before". hammer_hook "hook_modes" "trace_switched".
  Hammer_spec_stats.
  Cd "../census". hammer_hook "hook_modes" "trace_switched".
  Cd "../after". hammer_hook "hook_modes" "trace_switched".
  Hammer_spec_stats.
  Cd "../..".
  trivial.
Qed.

Test Hammer PredicatePatternRules.
Test Hammer DataPatternRules.
Test Hammer LocalFacts.
Hammer_spec_limits "family_size_factor" 1.
Hammer_spec_limits "charge_skipped" 1.

Lemma trace_conservative (x y n : nat) (s : Side x y) (h : fin (S n)) :
  True.
Proof.
  Cd "trace/before". hammer_hook "hook_modes" "trace_conservative".
  Cd "../census". hammer_hook "hook_modes" "trace_conservative".
  Cd "../after". hammer_hook "hook_modes" "trace_conservative".
  Cd "../..".
  trivial.
Qed.

Hammer_spec_limits "family_size_factor" 4.

(* The defaults again, for the goals below. *)
Unset Hammer PredicatePatternRules.
Unset Hammer DataPatternRules.
Unset Hammer LocalFacts.

(* A context the hook cannot read: the local definition of x is an
   existential variable.  The hook comes after the tactic that makes it. *)
Goal True.
Proof.
  evar (x : nat).
  hammer_hook "hook_modes" "cen_evar".
Abort.

From Corelib Require Import PrimArray.

(* A hypothesis whose type cannot be converted, beside one that can. *)
Lemma cen_array (h : ev 0) (a : array nat) (e : a = [| 0 | 0 |]) : True.
Proof.
  hammer_hook "hook_modes" "cen_array".
  trivial.
Qed.

(* A hypothesis in a family beside an equality whose type cannot be
   converted: the local equalities, which every hypothesis in a family
   reads, cannot be read, so neither h nor g is decided, as no problem of
   the goal is written. *)
Lemma cen_unread_eq (h : ev 0) (a : array nat) (e : a = [| 0 | 0 |])
  (g : ev 2) : True.
Proof.
  hammer_hook "hook_modes" "cen_unread_eq".
  trivial.
Qed.

(* A family whose constructors cannot all be read, since one of them has a
   premise that cannot be converted: it is in families, by its declaration,
   and nothing that needs its constructors counts. *)
Inductive arrfam : nat -> Prop :=
| arrfam0 : forall a : array nat, a = [| 0 | 0 |] -> arrfam 0
| arrfam1 : arrfam 1.

Lemma cen_unread_ctors : arrfam 1 -> True.
Proof.
  hammer_hook "hook_modes" "cen_unread_ctors".
  trivial.
Qed.
