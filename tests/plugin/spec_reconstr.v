(* The fourteen probe goals of spec_defs.v (g01-g11 and p01-p03) through live
   hammer, with the ATPs and SAutoLimit 0, so that every goal goes to the
   provers and is reconstructed from their core, then p01-p03 once more
   under Hammer PredicatePatternRules, with the rules of ev at its patterns
   beside its generic inverse, g02, g03, g05, g08 and g10 once more under
   Hammer DataPatternRules, with the rules of vec and fin, and g05 once more
   with Vampire alone, at the end, followed by a goal over evn of
   chain_defs.v with Hammer LocalFacts set, which is unset for the goals
   before it.  Each is stated after [intros] with explicit names;
   spec_replay.v replays fixed cores of some of them without a prover.

   The comment before each lemma says what the goal exercises and records
   the reconstruction batch and tactic it closed with on the development
   machine.  The answering prover, and the winning tactic within a batch,
   vary between runs; no batch number is asserted.  Batch 8 is the batch of
   the [dep: on] tactics; "pretactics" is the phase before batch 1.  The
   routing goals close only in batch 8, after batches 1-7 have run, which
   is where most of the time of this file goes.

   The objects of this file are blacklisted from premise selection, so that
   no probe is proved from a probe proved before it and each goal
   reconstructs from the declarations of spec_defs and the library;
   hypotheses are unaffected. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

Set Hammer SAutoLimit 0.
Add Search Blacklist "spec_reconstr.".

(* The goals before evn_local_fact probe the generic inverses, the rules at
   patterns and the routing; the local facts of their hypotheses would
   state their conclusions, so they are run without them. *)
Unset Hammer LocalFacts.

(* Clearing: the core names the typing of h and the inversion of packet but
   no dependency that resolves to h; h is kept as the owner of $_typeof_h.
   Batch 1, hauto inv: packet. *)
Lemma g01 : forall n, packet n -> P n.
Proof.
  intros n h.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on. *)
Lemma g02 : forall A (v : vec A 0), v = vnil A.
Proof.
  intros A v.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on. *)
Lemma g03 : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  intros A n v.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on. *)
Lemma g04 : forall A n (v : vec A (S n)), v = vcons A n (vhd A n v) (vtl A n v).
Proof.
  intros A n v.
  hammer.
Qed.

(* Clearing: x : fin 0 lies in an empty fiber, so the axioms are refutable
   without the conjecture.  E answers ContradictoryAxioms, CVC4 Theorem, and
   Vampire either, depending on the premises; either status leads to a
   reconstruction attempt.  x is kept as the owner of $_typeof_x.  Batch 1,
   hauto inv: fin. *)
Lemma g05 : forall (x : fin 0), False.
Proof.
  intros x.
  hammer.
Qed.

(* Needs no inversion (n := 0).  Pretactics, srun (eauto). *)
Lemma g06 : forall k (h : app2 k), exists n m, k = n + m.
Proof.
  intros k h.
  hammer.
Qed.

(* Clearing: h is kept as the owner of $_typeof_h.  Batch 1,
   hauto inv: appf. *)
Lemma g07 : forall k (h : appf k), exists n m, k = f n m.
Proof.
  intros k h.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on. *)
Lemma g08 : forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y.
Proof.
  intros n x.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on or hauto dep: on. *)
Lemma g09 : forall A n (v w : vec A (S n)),
    vhd A n v = vhd A n w -> vtl A n v = vtl A n w -> v = w.
Proof.
  intros A n v w hhd htl.
  hammer.
Qed.

(* Routing: batch 8, hauto lq: on dep: on. *)
Lemma g10 : forall A (v : vec A 2), exists x y, v = vcons A 1 x (vcons A 0 y (vnil A)).
Proof.
  intros A v.
  hammer.
Qed.

(* A dependent pair: batch 1, hauto inv: dpair. *)
Lemma g11 : forall (p : dpair nat fin), exists a b, p = dp nat fin a b.
Proof.
  intros p.
  hammer.
Qed.

(* Predicates: inversion of ev.  Batch 1, hauto inv: ev, nat. *)
Lemma p01 : forall n, ev (S (S n)) -> ev n.
Proof.
  intros n h.
  hammer.
Qed.

(* Predicates: batch 1, hauto inv: ev. *)
Lemma p02 : ev 1 -> False.
Proof.
  intros h.
  hammer.
Qed.

(* Predicates: batch 1, hauto inv: ev, nat or
   hauto lq: on inv: ev, nat. *)
Lemma p03 : forall n, ev (S (S (S (S n)))) -> ev n.
Proof.
  intros n h.
  hammer.
Qed.

(* p01-p03 with the rules of ev at its patterns: ~ev(S(O)) and
   ev(S(S(k))) -> ev(k), each closed by the core of the ATPs and
   reconstructed as without them. *)
Set Hammer PredicatePatternRules.

Lemma p01_rules : forall n, ev (S (S n)) -> ev n.
Proof.
  intros n h.
  hammer.
Qed.

Lemma p02_rules : ev 1 -> False.
Proof.
  intros h.
  hammer.
Qed.

Lemma p03_rules : forall n, ev (S (S (S (S n)))) -> ev n.
Proof.
  intros n h.
  hammer.
Qed.

Unset Hammer PredicatePatternRules.

(* g02, g03, g05, g08 and g10 under Hammer DataPatternRules, with the
   rules of vec and fin at their patterns beside their generic inverses:
   X = vnil(A) at vec A O; Nat(k) and the spine vcons at vec A (S k);
   ~HasType(X, fin O); and F1 or FS at fin (S k). *)
Set Hammer DataPatternRules.

Lemma g02_rules : forall A (v : vec A 0), v = vnil A.
Proof.
  intros A v.
  hammer.
Qed.

Lemma g03_rules : forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Proof.
  intros A n v.
  hammer.
Qed.

Lemma g05_rules : forall (x : fin 0), False.
Proof.
  intros x.
  hammer.
Qed.

Lemma g08_rules : forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y.
Proof.
  intros n x.
  hammer.
Qed.

Lemma g10_rules : forall A (v : vec A 2),
    exists x y, v = vcons A 1 x (vcons A 0 y (vnil A)).
Proof.
  intros A v.
  hammer.
Qed.

Unset Hammer DataPatternRules.

(* g05 with Vampire alone.  The run on the slice of 64 premises answers
   Theorem first.  On the problem of 1024 premises Vampire's refutation does
   not use the conjecture and it answers ContradictoryAxioms, but it needs
   about half of the time limit for that, too close to the limit for a live
   test; spec_replay.v replays that answer from a fixed output.  Only the
   reconstruction is required here, not a particular status.  Batch 1,
   hauto inv: fin. *)
Unset Hammer Eprover.
Unset Hammer CVC4.
Unset Hammer Z3.
Set Hammer Vampire.

Lemma g05_vampire : forall (x : fin 0), False.
Proof.
  intros x.
  hammer.
Qed.

(* With Vampire alone and Hammer LocalFacts set, a goal over evn of
   chain_defs.v, required here, after the other goals, so that its
   declarations are among the premises of none of them.  The local fact of
   h is in the family evn, its chain through odd, and reconstruction is
   given evn and odd, the other family of the block, as hints; the replay
   hinv_evn of spec_replay.v closes the goal from that fact alone, which
   evn alone as a hint does not.  Batch 1, hauto inv: odd, evn. *)
Require chain_defs.
Set Hammer LocalFacts.

Lemma evn_local_fact :
  forall n (h : chain_defs.evn (S (S (S n)))), chain_defs.odd n.
Proof.
  intros n h.
  hammer.
Qed.
