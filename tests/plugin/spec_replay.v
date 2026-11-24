(* Prover-free replays of fixed ATP cores (cores/, see cores/README.md) with
   hammer_replay, against the probe definitions of spec_defs.v.  Each lemma
   prints a "spec_replay: begin <lemma>" marker; check-spec-replay.sh reads
   the output between one marker and the next.  The intros names are those
   the cores were captured with, so that $_typeof_<hyp> names the
   hypothesis.

   Hammer ClearUnused keeps its default (on) throughout.  g01, g05 and g07
   close only because the hypothesis the inversion acts on is kept as the
   owner of its typing axiom; under Unset Hammer OwnerRetention, at the end,
   it is cleared and the same replays fail. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

Lemma g01_vampire : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_vampire".
  intros n h.
  hammer_replay "vampire" "cores/g01-vampire.out".
Qed.
Print Assumptions g01_vampire.

Lemma g01_eprover : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_eprover".
  intros n h.
  hammer_replay "eprover" "cores/g01-eprover.out".
Qed.
Print Assumptions g01_eprover.

(* No inverse in the core: only the typing of h and the conjecture. *)
Lemma g01_typing_only : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_typing_only".
  intros n h.
  hammer_replay "cvc4" "cores/g01-typing-only.out".
Qed.
Print Assumptions g01_typing_only.

Lemma g05_vampire : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire".
  intros x.
  hammer_replay "vampire" "cores/g05-vampire.out".
Qed.
Print Assumptions g05_vampire.

Lemma g05_eprover : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_eprover".
  intros x.
  hammer_replay "eprover" "cores/g05-eprover.out".
Qed.
Print Assumptions g05_eprover.

Lemma g07_vampire : forall k (h : spec_defs.appf k), exists n m, k = f n m.
Proof.
  idtac "spec_replay: begin g07_vampire".
  intros k h.
  hammer_replay "vampire" "cores/g07-vampire.out".
Qed.
Print Assumptions g07_vampire.

Lemma g07_eprover : forall k (h : spec_defs.appf k), exists n m, k = f n m.
Proof.
  idtac "spec_replay: begin g07_eprover".
  intros k h.
  hammer_replay "eprover" "cores/g07-eprover.out".
Qed.
Print Assumptions g07_eprover.

Lemma g03_eprover :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_eprover".
  intros A n v.
  hammer_replay "eprover" "cores/g03-eprover.out".
Qed.
Print Assumptions g03_eprover.

(* Closed by the first batch, without eq_rect_eq. *)
Lemma p01_eprover : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_eprover".
  intros n h.
  hammer_replay "eprover" "cores/p01-eprover.out".
Qed.
Print Assumptions p01_eprover.

Lemma p01_vampire : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_vampire".
  intros n h.
  hammer_replay "vampire" "cores/p01-vampire.out".
Qed.
Print Assumptions p01_vampire.

(* The status gate accepts only Theorem: the unedited E output for g05
   (ContradictoryAxioms) is refused before any reconstruction.  An unknown
   format and a missing file are errors too. *)
Lemma replay_errors : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin replay_errors".
  intros x.
  Fail hammer_replay "eprover" "cores/g05-eprover.contradictory.out".
  Fail hammer_replay "spass" "cores/g05-eprover.out".
  Fail hammer_replay "eprover" "cores/missing.out".
Abort.

(* The negative controls: without the retention of owners the inverted
   hypothesis is cleared, and the replays above fail. *)
Unset Hammer OwnerRetention.

Lemma g01_vampire_unretained : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_vampire_unretained".
  intros n h.
  Fail hammer_replay "vampire" "cores/g01-vampire.out".
Abort.

Lemma g01_eprover_unretained : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_eprover_unretained".
  intros n h.
  Fail hammer_replay "eprover" "cores/g01-eprover.out".
Abort.

Lemma g05_vampire_unretained : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire_unretained".
  intros x.
  Fail hammer_replay "vampire" "cores/g05-vampire.out".
Abort.

Lemma g05_eprover_unretained : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_eprover_unretained".
  intros x.
  Fail hammer_replay "eprover" "cores/g05-eprover.out".
Abort.

Lemma g07_vampire_unretained :
  forall k (h : spec_defs.appf k), exists n m, k = f n m.
Proof.
  idtac "spec_replay: begin g07_vampire_unretained".
  intros k h.
  Fail hammer_replay "vampire" "cores/g07-vampire.out".
Abort.

Lemma g07_eprover_unretained :
  forall k (h : spec_defs.appf k), exists n m, k = f n m.
Proof.
  idtac "spec_replay: begin g07_eprover_unretained".
  intros k h.
  Fail hammer_replay "eprover" "cores/g07-eprover.out".
Abort.
