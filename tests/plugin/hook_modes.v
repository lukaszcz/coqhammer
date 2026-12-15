(* The evaluation hook hammer_hook, which run-hook-modes.sh runs in each
   mode of coqhammer.opt, each run in a directory of its own.  The proof after
   the hook is the one for the goal as stated, so in an introduced mode it
   goes through only if the hook restored the goal. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

Lemma p01 : forall n, ev (S (S n)) -> ev n.
Proof.
  hammer_hook "hook_modes" "p01".
  intros n h. inversion h. assumption.
Qed.

Lemma g05 (x : fin 0) : False.
Proof.
  hammer_hook "hook_modes" "g05".
  inversion x.
Qed.
