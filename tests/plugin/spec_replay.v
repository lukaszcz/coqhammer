(* Prover-free replays of fixed ATP cores (cores/, see cores/README.md) with
   hammer_replay, against the probe definitions of spec_defs.v.  Each lemma
   prints a "spec_replay: begin <lemma>" marker; check-spec-replay.sh reads
   the output between one marker and the next.  The intros names are those
   the cores were captured with, so that $_typeof_<hyp> names the
   hypothesis.

   Hammer ClearUnused keeps its default (on) throughout.  g01, g05 and g07
   close only because the hypothesis the inversion acts on is kept as the
   owner of its typing axiom; under Unset Hammer OwnerRetention, at the end,
   it is cleared and the same replays fail.

   A status of ContradictoryAxioms, a refutation of the axioms that needs no
   conjecture, leads to a reconstruction attempt as Theorem does; the goal
   still closes only if the reconstructed proof checks. *)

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

(* The refutations of the axioms alone that Vampire and E found for g05,
   replayed with the status they report. *)
Lemma g05_vampire_contradictory : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire_contradictory".
  intros x.
  hammer_replay "vampire" "cores/g05-vampire.contradictory.out".
Qed.
Print Assumptions g05_vampire_contradictory.

Lemma g05_eprover_contradictory : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_eprover_contradictory".
  intros x.
  hammer_replay "eprover" "cores/g05-eprover.contradictory.out".
Qed.
Print Assumptions g05_eprover_contradictory.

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

(* The status gate accepts only Theorem and ContradictoryAxioms: E's proof
   records for g05 under the status Timeout are refused before any
   reconstruction.  An unknown format and a missing file are errors too. *)
Lemma replay_errors : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin replay_errors".
  intros x.
  Fail hammer_replay "eprover" "cores/g05-eprover.timeout.out".
  Fail hammer_replay "spass" "cores/g05-eprover.contradictory.out".
  Fail hammer_replay "eprover" "cores/missing.out".
Abort.

(* Which hypotheses survive clearing, for every kind of owner name.  The
   checker reads the named context the tactics run on (the context line of
   hammer_replay), not a proposed clear.  Each goal has an unrelated local u,
   which must be cleared. *)

(* The g01 core (n h), replayed with an unrelated local added: the inverted
   hypothesis h, named only as the subject of its typing, is kept. *)
Lemma owner_inverted :
  forall n (h : spec_defs.packet n) (u : bool), P n.
Proof.
  idtac "spec_replay: begin owner_inverted".
  intros n h u.
  hammer_replay "vampire" "cores/g01-vampire.out".
Qed.
Print Assumptions owner_inverted.

(* A bare proof hypothesis with a Unicode initial, which the initial-letter
   filter of the dependencies drops, so only its ownership keeps it. *)
Lemma owner_unicode : forall n (δ : n = 0) (u : bool), n = 0.
Proof.
  idtac "spec_replay: begin owner_unicode".
  intros n δ u.
  hammer_replay "cvc4" "cores/owner-unicode.out".
Qed.
Print Assumptions owner_unicode.

(* The definition axiom of a local definition: d is kept, and with it k, on
   which its body depends; neither occurs in the goal. *)
Lemma owner_local_def : forall (k : nat) (u : bool), exists m : nat, m = m.
Proof.
  idtac "spec_replay: begin owner_local_def".
  intros k u.
  pose (d := S k).
  hammer_replay "cvc4" "cores/owner-local-def.out".
Qed.
Print Assumptions owner_local_def.

(* A qualified global is never shortened to a local: the local named like
   the last segment of spec_replay.shadowed is cleared, and the lemma itself
   is used. *)
Lemma shadowed : forall n, n + 0 = n.
Proof.
  induction n; simpl; congruence.
Qed.

Lemma owner_qualified_global : forall n (shadowed : bool), n + 0 = n.
Proof.
  idtac "spec_replay: begin owner_qualified_global".
  intros n shadowed.
  hammer_replay "cvc4" "cores/owner-qualified-global.out".
Qed.
Print Assumptions owner_qualified_global.

(* Its positive twin: a bare name that is a hypothesis names the hypothesis
   only, although the global spec_replay.shadowed has the same short name.
   The local shadowed, which the goal needs and the lemma cannot replace, is
   kept; resolving the name to the lemma would clear it. *)
Lemma owner_bare_hypothesis :
  forall n (shadowed : n + 0 = 1) (u : bool), n + 0 = 1.
Proof.
  idtac "spec_replay: begin owner_bare_hypothesis".
  intros n shadowed u.
  hammer_replay "cvc4" "cores/owner-bare-hypothesis.out".
Qed.
Print Assumptions owner_bare_hypothesis.

(* The inversion hints and owners of rule names no translation emits yet.
   An ordinal inversion name gives the hint packet, and h is kept as the
   subject of its typing. *)
Lemma inversion_ordinal :
  forall n (h : spec_defs.packet n) (u : bool), P n.
Proof.
  idtac "spec_replay: begin inversion_ordinal".
  intros n h u.
  hammer_replay "cvc4" "cores/inversion-ordinal.out".
Qed.
Print Assumptions inversion_ordinal.

(* A local fact gives the hint packet and keeps both h and the equality e,
   which occurs neither in the goal nor in the type of h. *)
Lemma hinv_equality :
  forall n m (h : spec_defs.packet n) (e : m = n) (u : bool), P n.
Proof.
  idtac "spec_replay: begin hinv_equality".
  intros n m h e u.
  hammer_replay "cvc4" "cores/hinv-equality.out".
Qed.
Print Assumptions hinv_equality.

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

Lemma g05_vampire_contradictory_unretained : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire_contradictory_unretained".
  intros x.
  Fail hammer_replay "vampire" "cores/g05-vampire.contradictory.out".
Abort.

Lemma g05_eprover_contradictory_unretained : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_eprover_contradictory_unretained".
  intros x.
  Fail hammer_replay "eprover" "cores/g05-eprover.contradictory.out".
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

(* The bare proof hypothesis of owner_unicode is cleared, as before owners
   were retained. *)
Lemma owner_unicode_unretained : forall n (δ : n = 0) (u : bool), n = 0.
Proof.
  idtac "spec_replay: begin owner_unicode_unretained".
  intros n δ u.
  Fail hammer_replay "cvc4" "cores/owner-unicode.out".
Abort.
