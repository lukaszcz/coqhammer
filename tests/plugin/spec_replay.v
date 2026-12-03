(* Prover-free replays of fixed ATP cores (cores/, see cores/README.md) with
   hammer_replay, against the probe definitions of spec_defs.v and, for
   the local facts in a mutual block, the families of chain_defs.v, and,
   for two local facts, NoDup of the standard library and the predicate
   evenish declared below.  Each
   lemma prints a "spec_replay: begin <lemma>" marker; check-spec-replay.sh
   reads the output between one marker and the next.  The rule of
   spec_replay.vo compiles this file with -test-mode, under which each Fail
   prints the message the command failed with, so that the checker can tell
   why.  The intros names are those the cores were captured with, so that
   $_typeof_<hyp> names the hypothesis.

   Hammer ClearUnused keeps its default (on) throughout.  g01, g05 and g07
   close only because the hypothesis the inversion acts on is kept as the
   owner of its typing axiom; under Unset Hammer OwnerRetention, at the end,
   it is cleared and the same replays fail.

   A status of ContradictoryAxioms, a refutation of the axioms that needs no
   conjecture, leads to a reconstruction attempt as Theorem does; the goal
   still closes only if the reconstructed proof checks. *)

From Hammer Require Import Hammer.
Require Import spec_defs.
Require chain_defs.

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

Lemma g01_z3 : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_z3".
  intros n h.
  hammer_replay "z3" "cores/g01-z3.out".
Qed.
Print Assumptions g01_z3.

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

(* E's proofs of p01 and g08 on problems of 1024 predictions whose inverses
   have no outer typing guard, the default of Hammer InversionGuardOmission:
   the inverse of ev or fin in each core has the family atom as its only
   typing antecedent.  With the guards, E finds no proof of either problem
   within 20 s. *)
Lemma p01_eprover_omission : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_eprover_omission".
  intros n h.
  hammer_replay "eprover" "cores/p01-eprover.omission.out".
Qed.
Print Assumptions p01_eprover_omission.

Lemma g08_eprover_omission :
  forall n (x : spec_defs.fin (S n)), x = F1 n \/ exists y, x = FS n y.
Proof.
  idtac "spec_replay: begin g08_eprover_omission".
  intros n x.
  hammer_replay "eprover" "cores/g08-eprover.omission.out".
Qed.
Print Assumptions g08_eprover_omission.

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

(* A name of a core that must resolve and does not is an error, raised
   before any hypothesis is cleared: a bare premise name that is not an
   identifier, an inverse of a family that does not exist, an inverse of a
   global that is not an inductive type, and a local fact inverting a
   hypothesis in a family that does not exist. *)
Lemma unresolved_bare : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin unresolved_bare".
  intros n h.
  Fail hammer_replay "cvc4" "cores/unresolved-bare.out".
Abort.

Lemma unresolved_inversion : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin unresolved_inversion".
  intros n h.
  Fail hammer_replay "cvc4" "cores/unresolved-inversion.out".
Abort.

Lemma inversion_not_inductive : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin inversion_not_inductive".
  intros n h.
  Fail hammer_replay "cvc4" "cores/inversion-not-inductive.out".
Abort.

Lemma unresolved_hinv : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin unresolved_hinv".
  intros n h.
  Fail hammer_replay "cvc4" "cores/unresolved-hinv.out".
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

(* The applied typing axiom of a function hypothesis, alone, without its
   membership: f is kept, and u cleared. *)
Lemma owner_applied_typing : forall (f : nat -> nat) (u : bool), exists m : nat, m = m.
Proof.
  idtac "spec_replay: begin owner_applied_typing".
  intros f u.
  hammer_replay "cvc4" "cores/owner-applied-typing.out".
Qed.
Print Assumptions owner_applied_typing.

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

(* Reconstruction from the cores E and Vampire found on the problems of
   goals cut down to the conjecture, the axioms of the hypotheses and one
   rule at a pattern or one local fact, each set under the switch the core
   was captured with (cores/README.md).  Each replay closes with Qed, and so
   does its copy below it, which states the same lemma with the same intros
   and the proof of which is the tactic one replay reported; which tactic of
   the winning batch wins can vary from run to run, so the checker asserts
   that the replay and the copy close, not that their tactics agree.  The
   assumptions of each are checked against an allowed set: none for a goal
   over a predicate, and at most Eqdep.Eq_rect_eq.eq_rect_eq for a goal
   over an indexed data family.  JMeq_eq is a theorem of the standard
   library proved from eq_rect_eq, so a proof through it prints
   eq_rect_eq. *)

(* E's core cites the rule of ev at S (S _) and the hypothesis h alone: the
   rule gives the hint ev, its suffix stripped, and h is kept as a
   dependency. *)
Set Hammer PredicatePatternRules.

Lemma p01_rule : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_rule".
  intros n h.
  hammer_replay "eprover" "cores/p01-rule-eprover.out".
Qed.
Print Assumptions p01_rule.

Lemma p01_rule_pasted : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_rule_pasted".
  intros n h.
  hauto inv: ev.
Qed.
Print Assumptions p01_rule_pasted.

Unset Hammer PredicatePatternRules.

(* Vampire's core cites the rule of vec at S _, the typing of v and the
   definition of the type A: the rule gives the hint vec, and v is kept as
   the subject of its typing.  The replay closes with a dep: on tactic, as
   does its copy, and that tactic depends on Eqdep.Eq_rect_eq.eq_rect_eq;
   the checker prints the assumptions of both. *)
Set Hammer DataPatternRules.

Lemma g03_rule :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_rule".
  intros A n v.
  hammer_replay "vampire" "cores/g03-rule-vampire.out".
Qed.
Print Assumptions g03_rule.

Lemma g03_rule_pasted :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_rule_pasted".
  intros A n v.
  hauto lq: on dep: on inv: vec.
Qed.
Print Assumptions g03_rule_pasted.

(* The same core, replayed with an unrelated local added: v is kept, and u
   cleared. *)
Lemma inversion_ordinal :
  forall A n (v : spec_defs.vec A (S n)) (u : bool),
    exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin inversion_ordinal".
  intros A n v u.
  hammer_replay "vampire" "cores/g03-rule-vampire.out".
Qed.
Print Assumptions inversion_ordinal.

Unset Hammer DataPatternRules.

(* A local fact in a family of a mutual block hints its family first and
   then the other families of the block, in the order of the block, which
   its chain may reach; the goals of chain_defs.v close with those hints,
   and not with the family of the fact alone. *)
Set Hammer LocalFacts.

Lemma hinv_evn :
  forall n (h : chain_defs.evn (S (S (S n)))), chain_defs.odd n.
Proof.
  idtac "spec_replay: begin hinv_evn".
  intros n h.
  hammer_replay "vampire" "cores/hinv-evn.out".
Qed.
Print Assumptions hinv_evn.

Lemma hinv_odd : forall n (h : chain_defs.odd (S (S n))), chain_defs.odd n.
Proof.
  idtac "spec_replay: begin hinv_odd".
  intros n h.
  hammer_replay "eprover" "cores/hinv-odd.out".
Qed.
Print Assumptions hinv_odd.

Lemma hinv_ta :
  forall n m (h : chain_defs.ta nat (S (S n)) (S m)), chain_defs.nd n.
Proof.
  idtac "spec_replay: begin hinv_ta".
  intros n m h.
  hammer_replay "vampire" "cores/hinv-ta.out".
Qed.
Print Assumptions hinv_ta.

(* Vampire's core cites the local fact of h alone, the two layers of the
   chain of NoDup at x :: y :: l.  At 16 predictions the inductive NoDup is
   not among the premises selected for the goal, while its constructors are:
   no inverse of NoDup, no rule of it at a pattern and no typing of it
   (spec_minimize.v asserts it), so the fact's name is all that gives the
   hint NoDup. *)
From Stdlib Require List.

Lemma nodup_fact :
  forall (x y : nat) l (h : List.NoDup (x :: y :: l)), ~ List.In x (y :: l).
Proof.
  idtac "spec_replay: begin nodup_fact".
  intros x y l h.
  hammer_replay "vampire" "cores/nodup-fact-vampire.out".
Qed.
Print Assumptions nodup_fact.

Lemma nodup_fact_pasted :
  forall (x y : nat) l (h : List.NoDup (x :: y :: l)), ~ List.In x (y :: l).
Proof.
  idtac "spec_replay: begin nodup_fact_pasted".
  intros x y l h.
  hauto lq: on inv: List.NoDup.
Qed.
Print Assumptions nodup_fact_pasted.

(* E's core cites the local fact of h alone, which consulted the equality e
   to specialize ev at k to ev at S (S m): the fact gives the hint ev and
   keeps both h and e, which occurs neither in the goal nor in the type of
   h, and u is cleared. *)
Lemma hinv_equality :
  forall k m (e : k = S (S m)) (h : spec_defs.ev k) (u : bool), ev m.
Proof.
  idtac "spec_replay: begin hinv_equality".
  intros k m e h u.
  hammer_replay "eprover" "cores/hinv-equality.out".
Qed.
Print Assumptions hinv_equality.

Lemma hinv_equality_pasted :
  forall k m (e : k = S (S m)) (h : spec_defs.ev k) (u : bool), ev m.
Proof.
  idtac "spec_replay: begin hinv_equality_pasted".
  intros k m e h u.
  hauto inv: ev.
Qed.
Print Assumptions hinv_equality_pasted.

(* A parity predicate, for a chained local fact: at i, with the equality
   e : i = S (S (S (S k))), the fact of h has two layers, evenish (S (S k))
   and evenish k, two successive inversions of h and an index equality. *)
Inductive evenish : nat -> Prop :=
| evenish_O : evenish 0
| evenish_SS : forall n, evenish n -> evenish (S (S n)).

(* Vampire's core cites the chained fact alone. *)
Lemma evenish_chain :
  forall i k, i = S (S (S (S k))) -> evenish i -> evenish k.
Proof.
  idtac "spec_replay: begin evenish_chain".
  intros i k e h.
  Time hammer_replay "vampire" "cores/evenish-vampire.out".
Qed.
Print Assumptions evenish_chain.

Lemma evenish_chain_pasted :
  forall i k, i = S (S (S (S k))) -> evenish i -> evenish k.
Proof.
  idtac "spec_replay: begin evenish_chain_pasted".
  intros i k e h.
  hauto lq: on inv: evenish.
Qed.
Print Assumptions evenish_chain_pasted.

(* The same replay with Hammer DirectedInversion, h being the hypothesis the
   fact names: the checker prints the winning batch and the time of both,
   and whether the directed arm closes the goal in an earlier batch; it
   asserts neither.  The plain replay closes the chain in its first batch,
   so the directed batch, second, is not reached. *)
Set Hammer DirectedInversion.

Lemma evenish_chain_directed :
  forall i k, i = S (S (S (S k))) -> evenish i -> evenish k.
Proof.
  idtac "spec_replay: begin evenish_chain_directed".
  intros i k e h.
  Time hammer_replay "vampire" "cores/evenish-vampire.out".
Qed.
Print Assumptions evenish_chain_directed.

Unset Hammer DirectedInversion.

Unset Hammer LocalFacts.

(* The experimental reconstruction arms, Hammer DepRouting and Hammer
   DirectedInversion, each set for its own lemmas only.  With both off, as
   above, every attempt has the eight batches of the reconstruction, the
   legacy Reconstr batches being absent because Reconstr is not loaded. *)

(* DepRouting: the batch of "dep: on" tactics runs second when an inversion
   hint needs dependent elimination, and the batches keep their order
   otherwise.  g03 and eqb_vec have such a hint (vec); p01 (ev, and nat for
   E), g01_typing_only (no hint) and ev_sixteen (ev) have none.

   ev_sixteen closes only in the batch of "dep: on" tactics, last with the
   option off, as here, and still last with it on, ev being a Prop family
   whose index needs no dependent elimination. *)
Lemma ev_sixteen : spec_defs.ev 16.
Proof.
  idtac "spec_replay: begin ev_sixteen".
  hammer_replay "cvc4" "cores/ev-inverse.out".
Qed.
Print Assumptions ev_sixteen.

(* The hint vec, an indexed data family, moves the batch of "dep: on"
   tactics, and the goal, which has no vec, closes only in a general batch:
   in the second batch, the first general one, with the option off, as
   here, and in the third with it on, the first general batch following the
   moved one.  The equation stays in the goal: introduced, it would be
   cleared, the core not naming it. *)
Lemma eqb_vec : forall n m : nat, Nat.eqb n m = true -> n = m.
Proof.
  idtac "spec_replay: begin eqb_vec".
  intros n m.
  hammer_replay "cvc4" "cores/vec-inverse.out".
Qed.
Print Assumptions eqb_vec.

Set Hammer DepRouting.

Lemma g03_eprover_dep_routing :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_eprover_dep_routing".
  intros A n v.
  hammer_replay "eprover" "cores/g03-eprover.out".
Qed.
Print Assumptions g03_eprover_dep_routing.

Lemma p01_eprover_dep_routing : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_eprover_dep_routing".
  intros n h.
  hammer_replay "eprover" "cores/p01-eprover.out".
Qed.
Print Assumptions p01_eprover_dep_routing.

Lemma p01_vampire_dep_routing : forall n, spec_defs.ev (S (S n)) -> ev n.
Proof.
  idtac "spec_replay: begin p01_vampire_dep_routing".
  intros n h.
  hammer_replay "vampire" "cores/p01-vampire.out".
Qed.
Print Assumptions p01_vampire_dep_routing.

(* Closed in the third batch, which routing would shift. *)
Lemma g01_typing_only_dep_routing : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_typing_only_dep_routing".
  intros n h.
  hammer_replay "cvc4" "cores/g01-typing-only.out".
Qed.
Print Assumptions g01_typing_only_dep_routing.

Lemma ev_sixteen_dep_routing : spec_defs.ev 16.
Proof.
  idtac "spec_replay: begin ev_sixteen_dep_routing".
  hammer_replay "cvc4" "cores/ev-inverse.out".
Qed.
Print Assumptions ev_sixteen_dep_routing.

Lemma eqb_vec_dep_routing : forall n m : nat, Nat.eqb n m = true -> n = m.
Proof.
  idtac "spec_replay: begin eqb_vec_dep_routing".
  intros n m.
  hammer_replay "cvc4" "cores/vec-inverse.out".
Qed.
Print Assumptions eqb_vec_dep_routing.

Unset Hammer DepRouting.

(* DirectedInversion: one more batch, right after the first, when the core
   says which hypotheses, one to three, the prover inverted. *)
Set Hammer DirectedInversion.

(* x, in the empty fiber fin 0, is named by its typing next to the inverse
   of fin, so the directed batch is added, its directed step being
   sdepinvert x, fin being an indexed data family.  That step alone closes
   an empty fiber, leaving no goal for the tactic of the batch, as
   g05_directed_step shows.  The directed batch is not reached, however: the
   first batch, whose inversion hints include fin, closes g05 before it
   runs, which is why only the batch count and the kept owner are asserted
   for g05_vampire_directed. *)
Lemma g05_vampire_directed : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire_directed".
  intros x.
  hammer_replay "vampire" "cores/g05-vampire.out".
Qed.
Print Assumptions g05_vampire_directed.

Lemma g05_directed_step : forall (x : spec_defs.fin 0), False.
Proof.
  intros x.
  sdepinvert x.
Qed.

Lemma g03_eprover_directed :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_eprover_directed".
  intros A n v.
  hammer_replay "eprover" "cores/g03-eprover.out".
Qed.
Print Assumptions g03_eprover_directed.

(* No directed hypothesis: a core naming no hypothesis, and one naming the
   typing of h but no inverse. *)
Lemma owner_qualified_global_directed : forall n (shadowed : bool), n + 0 = n.
Proof.
  idtac "spec_replay: begin owner_qualified_global_directed".
  intros n shadowed.
  hammer_replay "cvc4" "cores/owner-qualified-global.out".
Qed.
Print Assumptions owner_qualified_global_directed.

Lemma g01_typing_only_directed : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_typing_only_directed".
  intros n h.
  hammer_replay "cvc4" "cores/g01-typing-only.out".
Qed.
Print Assumptions g01_typing_only_directed.

(* Three local facts give three directed hypotheses, four give none.  E's
   cores cite the fact of each hypothesis, ev n, ev m, ... for ev at
   S (S n), S (S m), ...; the first batch closes either goal, before the
   directed batch, and the batches are fixed before any runs. *)
Lemma hinv_three_directed :
  forall n m k (h1 : spec_defs.ev (S (S n))) (h2 : spec_defs.ev (S (S m)))
    (h3 : spec_defs.ev (S (S k))), ev n /\ ev m /\ ev k.
Proof.
  idtac "spec_replay: begin hinv_three_directed".
  intros n m k h1 h2 h3.
  hammer_replay "eprover" "cores/hinv-three.out".
Qed.
Print Assumptions hinv_three_directed.

Lemma hinv_four_directed :
  forall n m k j (h1 : spec_defs.ev (S (S n))) (h2 : spec_defs.ev (S (S m)))
    (h3 : spec_defs.ev (S (S k))) (h4 : spec_defs.ev (S (S j))),
    ev n /\ ev m /\ ev k /\ ev j.
Proof.
  idtac "spec_replay: begin hinv_four_directed".
  intros n m k j h1 h2 h3 h4.
  hammer_replay "eprover" "cores/hinv-four.out".
Qed.
Print Assumptions hinv_four_directed.

Unset Hammer DirectedInversion.

(* The family ev of h hidden behind two definitions.  When the tactics of
   sauto look for a hypothesis to invert, they unfold one definition at the
   head of its type, so none of them inverts h, and no batch closes the goal
   (ev_hidden).  The directed step reduces the type of h fully, and with
   DirectedInversion the directed batch, second, closes it after sinvert h,
   ev being a Prop family whose index needs no dependent elimination
   (ev_hidden_directed).  The reported tactic is the proof of one of the
   fresh copies of ev_hidden_directed pasted below, which closed when the
   file compiled. *)
Definition ev_once (n : nat) := spec_defs.ev n.
Definition ev_twice (n : nat) := ev_once n.

Lemma ev_hidden : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  idtac "spec_replay: begin ev_hidden".
  intros n h.
  Fail hammer_replay "cvc4" "cores/ev-hidden.out".
Abort.

Set Hammer DirectedInversion.

Lemma ev_hidden_directed : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  idtac "spec_replay: begin ev_hidden_directed".
  intros n h.
  hammer_replay "cvc4" "cores/ev-hidden.out".
Qed.
Print Assumptions ev_hidden_directed.

Unset Hammer DirectedInversion.

Lemma ev_hidden_pasted_hauto : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  intros n h.
  sinvert h; hauto inv: ev.
Qed.

Lemma ev_hidden_pasted_qauto : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  intros n h.
  sinvert h; qauto inv: ev.
Qed.

Lemma ev_hidden_pasted_hfcrush : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  intros n h.
  sinvert h; hfcrush inv: ev.
Qed.

Lemma ev_hidden_pasted_hauto_lq : forall n (h : ev_twice (S (S n))), ev n.
Proof.
  intros n h.
  sinvert h; hauto lq: on inv: ev.
Qed.

(* Both arms: the directed batch runs second and the batch of "dep: on"
   tactics, moved by a hint that needs dependent elimination, third.  g03
   still closes in the directed batch, after sdepinvert v.  The local fact
   of h in packet, which E's core of g01 in hinv.out cites, gives the hint
   packet and directs sdepinvert h, which does not help with ev 16; that
   goal closes only in the batch of "dep: on" tactics, as ev_sixteen does,
   here third. *)
Set Hammer DepRouting.
Set Hammer DirectedInversion.

Lemma g03_eprover_both :
  forall A n (v : spec_defs.vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  idtac "spec_replay: begin g03_eprover_both".
  intros A n v.
  hammer_replay "eprover" "cores/g03-eprover.out".
Qed.
Print Assumptions g03_eprover_both.

Lemma ev_sixteen_both : forall n (h : spec_defs.packet n), spec_defs.ev 16.
Proof.
  idtac "spec_replay: begin ev_sixteen_both".
  intros n h.
  hammer_replay "eprover" "cores/hinv.out".
Qed.
Print Assumptions ev_sixteen_both.

Unset Hammer DirectedInversion.
Unset Hammer DepRouting.

(* A predicate whose index type, {n : nat & fin n}, has a constructor,
   existT, with a field whose type depends on an earlier field, so that its
   inversion needs dependent elimination.  Inverting x below needs the
   dependent injectivity of existT: the tactics of the first batch do not
   terminate on the goal, and "sinvert x" followed by them does not close it
   either.  The section lowers the time limit of a batch to 1 s, the winning
   tactics taking a few milliseconds. *)
Inductive pinned : {n : nat & spec_defs.fin n} -> Prop :=
| pin : pinned (existT _ 2 (spec_defs.F1 1)).

Section Pinned.

Local Set Hammer ReconstrLimit 1.

(* The batch of "dep: on" tactics, second, closes the goal. *)
Set Hammer DepRouting.

Lemma pinned_dep_routing :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  idtac "spec_replay: begin pinned_dep_routing".
  intros y x.
  hammer_replay "cvc4" "cores/pinned.out".
Qed.
Print Assumptions pinned_dep_routing.

Unset Hammer DepRouting.

(* The directed batch, second, closes the goal after sdepinvert x. *)
Set Hammer DirectedInversion.

Lemma pinned_directed :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  idtac "spec_replay: begin pinned_directed".
  intros y x.
  hammer_replay "cvc4" "cores/pinned.out".
Qed.
Print Assumptions pinned_directed.

Unset Hammer DirectedInversion.

End Pinned.

(* The tactic pinned_directed reports, pasted into fresh proofs: one lemma
   for each tactic of the directed batch, any of which can win.  The checker
   requires each of them to state pinned_directed and to introduce as it
   does, and the reported tactic to be the proof of one of them. *)
Lemma pinned_pasted_hauto :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  intros y x.
  sdepinvert x; hauto inv: pinned.
Qed.

Lemma pinned_pasted_qauto :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  intros y x.
  sdepinvert x; qauto inv: pinned.
Qed.

Lemma pinned_pasted_hfcrush :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  intros y x.
  sdepinvert x; hfcrush inv: pinned.
Qed.

Lemma pinned_pasted_hauto_lq :
  forall (y : spec_defs.fin 2) (x : pinned (existT _ 2 y)), y = F1 1.
Proof.
  intros y x.
  sdepinvert x; hauto lq: on inv: pinned.
Qed.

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

Lemma g01_z3_unretained : forall n, spec_defs.packet n -> P n.
Proof.
  idtac "spec_replay: begin g01_z3_unretained".
  intros n h.
  Fail hammer_replay "z3" "cores/g01-z3.out".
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

(* A directed hypothesis is one the tactics see: x, cleared here, is not
   inverted, and no batch is added. *)
Set Hammer DirectedInversion.

Lemma g05_vampire_directed_unretained : forall (x : spec_defs.fin 0), False.
Proof.
  idtac "spec_replay: begin g05_vampire_directed_unretained".
  intros x.
  Fail hammer_replay "vampire" "cores/g05-vampire.out".
Abort.

Unset Hammer DirectedInversion.
