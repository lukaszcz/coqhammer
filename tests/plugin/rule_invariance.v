(* The rules of a family and the local facts of its hypotheses are the same
   in every problem they reach: whatever premises are selected, with the
   declaration of an index type or without it, whatever else the
   environment holds, whichever family is translated first and with the
   caches cold or warm, and when a limit cuts a cover or a fact short.
   With Hammer PredicatePatternRules and DataPatternRules set on top of
   the defaults, and LocalFacts, a default, set explicitly as well, the
   file dumps one goal of each family below at 16, 128 and 1024
   predictions, after an unrelated lemma is declared at 128, and as the
   problems hammer_replay_min writes from a core naming one
   rule of the family alone and from one naming the local fact of its
   hypothesis alone; it dumps goals with 2 and 16 inhabitants of fin, the
   bundles of the families with the rules and without them, goals with a
   cover and a local fact cut off by a lowered limit, the bundles of ev and
   vec translated in both orders and again, and the goal over vec bool at
   16, 128 and 1024 predictions with Hammer MembershipBridge set, which is
   unset by default.
   check-rule-invariance.sh compares the dumps with canon-rules.py.  A dump
   of a goal starts from a fresh translation state, so no Hammer_cleanup is
   needed between them. *)

From Hammer Require Import Hammer.
Require Import spec_defs chain_defs.

(* A polymorphic predicate, at a lambda below. *)
Inductive allp (A : Type) (P : A -> Prop) : list A -> Prop :=
| ap_nil : allp A P nil
| ap_cons : forall x l, P x -> allp A P l -> allp A P (cons x l).

(* A family indexed by a mutual fixpoint, which computes through its
   siblings: fam_c (c0 (S (S n))) is fam_c (S (S (c2 n))). *)
Fixpoint c0 (n : nat) : nat :=
  match n with O => 0 | S k => S (c1 k) end
with c1 (n : nat) : nat :=
  match n with O => 0 | S k => S (c2 k) end
with c2 (n : nat) : nat :=
  match n with O => 0 | S k => S (c0 k) end.
Inductive fam_c : nat -> Set := mkc : forall n, fam_c (c0 (S (S n))).

Set Hammer PredicatePatternRules.
Set Hammer DataPatternRules.
Set Hammer LocalFacts.

(* One goal of each family, its hypothesis h, at 16, 128 and 1024
   predictions; at 1024 the minimized problems too. *)
Set Hammer Predictions 16.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-ev-16.p". Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "ri-fin-16.p". Abort.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-vec-16.p". Abort.
Goal forall n (h : packet n), P n.
Proof. intros. hammer_dump "ri-packet-16.p". Abort.
Goal forall l (h : allp nat (fun k => 0 < k) (1 :: 2 :: l)), 0 < 2.
Proof. intros. hammer_dump "ri-allp-16.p". Abort.
Goal forall k (h : fam_c (S (S (S k)))), True.
Proof. intros. hammer_dump "ri-famc-16.p". Abort.

Set Hammer Predictions 128.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-ev-128.p". Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "ri-fin-128.p". Abort.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-vec-128.p". Abort.
Goal forall n (h : packet n), P n.
Proof. intros. hammer_dump "ri-packet-128.p". Abort.
Goal forall l (h : allp nat (fun k => 0 < k) (1 :: 2 :: l)), 0 < 2.
Proof. intros. hammer_dump "ri-allp-128.p". Abort.
Goal forall k (h : fam_c (S (S (S k)))), True.
Proof. intros. hammer_dump "ri-famc-128.p". Abort.

Set Hammer Predictions 1024.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-ev-1024.p".
  hammer_replay_min "cvc4" "cores/rule-ev.out" "ri-ev-rule.p".
  hammer_replay_min "cvc4" "cores/hinv-ev.out" "ri-ev-fact.p".
Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "ri-fin-1024.p".
  hammer_replay_min "cvc4" "cores/rule-fin.out" "ri-fin-rule.p".
  hammer_replay_min "cvc4" "cores/hinv-fin.out" "ri-fin-fact.p".
Abort.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-vec-1024.p".
  hammer_replay_min "cvc4" "cores/rule-vec.out" "ri-vec-rule.p".
  hammer_replay_min "cvc4" "cores/hinv-vec.out" "ri-vec-fact.p".
Abort.
Goal forall n (h : packet n), P n.
Proof. intros. hammer_dump "ri-packet-1024.p".
  hammer_replay_min "cvc4" "cores/rule-packet.out" "ri-packet-rule.p".
  hammer_replay_min "eprover" "cores/hinv.out" "ri-packet-fact.p".
Abort.
Goal forall l (h : allp nat (fun k => 0 < k) (1 :: 2 :: l)), 0 < 2.
Proof. intros. hammer_dump "ri-allp-1024.p".
  hammer_replay_min "cvc4" "cores/rule-allp.out" "ri-allp-rule.p".
  hammer_replay_min "cvc4" "cores/hinv-allp.out" "ri-allp-fact.p".
Abort.
Goal forall k (h : fam_c (S (S (S k)))), True.
Proof. intros. hammer_dump "ri-famc-1024.p".
  hammer_replay_min "cvc4" "cores/rule-famc.out" "ri-famc-rule.p".
  hammer_replay_min "cvc4" "cores/hinv-famc.out" "ri-famc-fact.p".
Abort.

(* An unrelated lemma about every family, which the premises at 128
   predictions hold from here on. *)
Lemma extra_premise : forall n (v : vec bool n) (x : fin n) (p : packet n),
    ev (n + n) \/ allp nat (fun k => 0 < k) nil \/ inhabited (fam_c n) ->
    True.
Proof. intros. exact I. Qed.

Set Hammer Predictions 128.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-ev-extra.p". Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "ri-fin-extra.p". Abort.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-vec-extra.p". Abort.
Goal forall n (h : packet n), P n.
Proof. intros. hammer_dump "ri-packet-extra.p". Abort.
Goal forall l (h : allp nat (fun k => 0 < k) (1 :: 2 :: l)), 0 < 2.
Proof. intros. hammer_dump "ri-allp-extra.p". Abort.
Goal forall k (h : fam_c (S (S (S k)))), True.
Proof. intros. hammer_dump "ri-famc-extra.p". Abort.

(* Inhabitants of fin: x_i of fin (S n), g_i of forall m, fin (S m). *)
Set Hammer Predictions 16.
Goal forall n (x1 : fin (S n)) (g1 : forall m, fin (S m)), True.
Proof. intros. hammer_dump "ri-inhabitants-2.p". Abort.
Goal forall n (x1 x2 x3 x4 x5 x6 x7 x8 : fin (S n))
    (g1 g2 g3 g4 g5 g6 g7 g8 : forall m, fin (S m)), True.
Proof. intros. hammer_dump "ri-inhabitants-16.p". Abort.

(* The bundles of the families with the rules and without them. *)
Hammer_dump_transl "ev" "ri-bundle-ev-on.p".
Hammer_dump_transl "fin" "ri-bundle-fin-on.p".
Hammer_dump_transl "vec" "ri-bundle-vec-on.p".
Hammer_dump_transl "allp" "ri-bundle-allp-on.p".
Hammer_dump_transl "fam_c" "ri-bundle-famc-on.p".
Unset Hammer PredicatePatternRules.
Unset Hammer DataPatternRules.
Hammer_cleanup.
Hammer_dump_transl "ev" "ri-bundle-ev-off.p".
Hammer_dump_transl "fin" "ri-bundle-fin-off.p".
Hammer_dump_transl "vec" "ri-bundle-vec-off.p".
Hammer_dump_transl "allp" "ri-bundle-allp-off.p".
Hammer_dump_transl "fam_c" "ri-bundle-famc-off.p".
Set Hammer PredicatePatternRules.
Set Hammer DataPatternRules.

(* ev and vec in both orders, cold and warm, and translated again without
   Hammer_cleanup: Hammer_transl drops the bundle it prints, which the
   next Hammer_dump_transl translates anew. *)
Hammer_cleanup.
Hammer_dump_transl "ev" "ri-order-ev-first.p".
Hammer_dump_transl "vec" "ri-order-vec-second.p".
Hammer_cleanup.
Hammer_dump_transl "vec" "ri-order-vec-first.p".
Hammer_dump_transl "ev" "ri-order-ev-second.p".
Hammer_transl "ev".
Hammer_transl "vec".
Hammer_dump_transl "ev" "ri-order-ev-again.p".
Hammer_dump_transl "vec" "ri-order-vec-again.p".
Goal forall n (h : ev (S (S (S (S n))))) (v : vec bool (S (S n))), True.
Proof. intros. hammer_dump "ri-order-ev-vec.p". Abort.
Goal forall n (v : vec bool (S (S n))) (h : ev (S (S (S (S n))))), True.
Proof. intros. hammer_dump "ri-order-vec-ev.p". Abort.

(* The goal over vec bool with Hammer MembershipBridge set, at 16, 128 and
   1024 predictions. *)
Set Hammer MembershipBridge.
Set Hammer Predictions 16.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-bridge-vec-16.p". Abort.
Set Hammer Predictions 128.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-bridge-vec-128.p". Abort.
Set Hammer Predictions 1024.
Goal forall n (h : vec bool (S (S n))),
    exists x y t, h = vcons bool _ x (vcons bool _ y t).
Proof. intros. hammer_dump "ri-bridge-vec-1024.p". Abort.
Unset Hammer MembershipBridge.

(* Cutoffs.  The cover of ev at cover_work 60 refuses the split of its
   leaf S _ after the branch S O, and that of fin at 100 the split of its
   root after the branch O; the local fact of ev at S (S (S (S n))) is cut
   after its first layer at hyp_work 71, and that of evl at nat -> nat and
   S (S k) at 175, the template of odl dropped with its lift; each as with
   hyp_layers 1. *)
Set Hammer Predictions 128.
Hammer_spec_limits "cover_work" 60.
Hammer_cleanup.
Hammer_spec_cover "ev".
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-cut-ev-cover.p". Abort.
Hammer_spec_limits "cover_work" 100.
Hammer_cleanup.
Hammer_spec_cover "fin".
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "ri-cut-fin-cover.p". Abort.
Hammer_spec_limits "cover_work" 16384.
Hammer_spec_limits "hyp_work" 71.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-cut-ev-fact.p". Abort.
Hammer_spec_limits "hyp_work" 175.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "ri-cut-evl-fact.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_layers" 1.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "ri-cut-ev-layers.p". Abort.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "ri-cut-evl-layers.p". Abort.
Hammer_spec_limits "hyp_layers" 8.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "ri-cut-evl-full.p". Abort.
