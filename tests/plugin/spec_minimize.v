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
  hammer_replay_min "cvc4" "cores/inversion-ordinal.out" "min-ordinal.p".
  hammer_replay_min "cvc4" "cores/hinv.out" "min-hinv.p".
  (* hammer_replay_min left the goal and its hypotheses unchanged. *)
  destruct h as [n' a b p].
  exact p.
Qed.
