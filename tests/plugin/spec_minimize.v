(* Prover-free tests of the minimized problem.  For a fixed core (cores/, see
   cores/README.md), hammer_replay_min writes the problem that one
   minimization step writes: the hypotheses and the accessible objects the
   core names, chosen by the selector of Provers.minimize.  The rule of
   spec_minimize.vo sets COQHAMMER_DUMP_DIR, so the problems are written to a
   temporary directory, which check-spec-minimize.sh reads.  The intros names
   are those the cores name. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* Named by none of the cores, but among the premises selected for the goal
   below: selected.p, the problem hammer_dump writes from them, holds it. *)
Lemma unrelated : forall n, P n -> P (S n) -> P n.
Proof. auto. Qed.

Set Hammer Predictions 64.

Lemma minimized_packet : forall n (h : spec_defs.packet n), P n.
Proof.
  intros n h.
  hammer_dump "selected.p".
  hammer_replay_min "cvc4" "cores/inversion-generic.out" "min-generic.p".
  (* hammer_replay_min left the goal and its hypotheses unchanged. *)
  destruct h as [n' a b p].
  exact p.
Qed.

(* E's core of g01 cites the local fact of h in packet alone. *)
Set Hammer LocalFacts.

Lemma minimized_packet_fact : forall n (h : spec_defs.packet n), P n.
Proof.
  intros n h.
  hammer_replay_min "eprover" "cores/hinv.out" "min-hinv.p".
  destruct h as [n' a b p].
  exact p.
Qed.

Unset Hammer LocalFacts.

(* E's core of p01 cites the rule of ev at S (S _) and h, and the
   hand-written ev-inverse.out the generic inverse of ev alone. *)
Set Hammer PredicatePatternRules.

Lemma minimized_rule : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  intros n h.
  hammer_replay_min "eprover" "cores/p01-rule-eprover.out" "min-rule.p".
  hammer_replay_min "cvc4" "cores/ev-inverse.out" "min-inverse.p".
  inversion h.
  assumption.
Qed.

Unset Hammer PredicatePatternRules.

(* Vampire's core cites the local fact of h in NoDup alone.  At 16
   predictions the inductive NoDup is not among the premises selected for
   the goal, while its constructors NoDup_nil and NoDup_cons are:
   selected-nodup.p, the problem hammer_dump writes from them, has the fact
   and the constructors' statements, and no inverse of NoDup, no rule of it
   at a pattern and no typing of it.  The hint NoDup comes from the name of
   the fact alone. *)
From Stdlib Require List.

Set Hammer LocalFacts.
Set Hammer Predictions 16.

Lemma minimized_fact :
  forall (x y : nat) l (h : List.NoDup (x :: y :: l)), ~ List.In x (y :: l).
Proof.
  intros x y l h.
  hammer_dump "selected-nodup.p".
  hammer_replay_min "vampire" "cores/nodup-fact-vampire.out" "min-fact.p".
  inversion h.
  assumption.
Qed.
