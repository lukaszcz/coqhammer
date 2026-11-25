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

