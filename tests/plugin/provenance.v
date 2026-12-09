(* Prover-free test of the provenance sidecar: hammer_dump "f.p" writes, beside
   the problem, f.p.prov, which names for every formula of the problem the
   bundles it came from (Provers.publish_atp).  The rule of provenance.vo sets
   COQHAMMER_DUMP_DIR, so the files are written to a temporary directory,
   which check-provenance.sh reads.  The goal has a data hypothesis [h], a
   proof hypothesis [p], a local definition [d], a hypothesis [g] of an
   arrow type, which shares the unfolding axiom of [nat -> nat] with the
   globals of that type, and a function [f] the hypotheses [e] and [q] apply
   to one and to two arguments, so that the TPTP writer defines two arity
   variants of [f], and a hypothesis [l : list bool], whose type has [bool]
   as a term.  The problem is dumped twice: as provenance.p, and as
   provenance-bridge.p with Hammer MembershipBridge set, which is unset by
   default, so that the problem has the membership bridge of [bool]. *)

From Hammer Require Import Hammer.

Inductive packet : nat -> Set := pack : forall n, packet n.

Inductive P : nat -> Prop :=
| P0 : P 0
| PS : forall n, P n -> P (S n).

(* Among the premises selected for the goal below. *)
Lemma packet_step : forall n, packet n -> P n -> P (S n).
Proof. intros n _ p. constructor. exact p. Qed.

Set Hammer Predictions 64.

Lemma dumped : forall n (h : packet n) (p : P n) (g : nat -> nat)
    (f : nat -> nat -> nat) (e : f n = f 0) (q : f n 0 = n) (l : list bool),
    P (S n).
Proof.
  intros n h p g f e q l.
  pose (d := S n).
  hammer_dump "provenance.p".
  Set Hammer MembershipBridge.
  hammer_dump "provenance-bridge.p".
  Unset Hammer MembershipBridge.
  exact (packet_step n h p).
Qed.
