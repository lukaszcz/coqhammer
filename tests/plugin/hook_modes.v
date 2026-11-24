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
