(* Prover-backed checks of Hammer IndexTerms, run by check-index-terms-atp.sh,
   which compiles this file with COQHAMMER_DUMP_DIR set and runs the ATPs on
   the problems it dumps.

   The constructor statement of [good] keeps the index as the declaration
   wrote it, [1 + k], so that it matches a goal stated the same way with no
   equation of [add]; the inversion axiom of [Good] states the exposed index
   [S k], and that of [Sum] the index [S (n + m)] over the named [add], so
   that eliminations at those indices need no equation either. *)

From Hammer Require Import Hammer.

Inductive Good : nat -> Prop := good : forall k, Good (1 + k).

Inductive Sum : nat -> Prop := sum : forall n m, Sum (S n + m).

Lemma intro_written : forall k, Good (1 + k).
Proof.
  intro k.
  hammer_dump "intro-good.p".
  hammer_replay_min "cvc4" "cores/index-good.out" "min-intro-good.p".
  apply good.
Qed.

Lemma elim_exposed : forall n, Good n -> exists k, n = S k.
Proof.
  intros n h.
  hammer_dump "elim-good.p".
  destruct h as [k].
  exists k; reflexivity.
Qed.

Lemma elim_sum : forall i, Sum i -> exists n m, i = S (n + m).
Proof.
  intros i h.
  hammer_dump "elim-sum.p".
  destruct h as [n m].
  exists n, m; reflexivity.
Qed.
