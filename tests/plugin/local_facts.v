(* The local facts of the hypotheses, which Hammer LocalFacts adds after the
   axiom of a hypothesis [h : I p u] as $_hinv_<h>$<I>: the constructors of
   I that survive at u, each with its unsolved fields as witnesses and the
   equation of h with its spine for a data family, or the conjuncts common
   to them.  The file prints whether the switch is set before anything is
   translated, dumps the problems of goals after intros with the switch set
   and unset, and counts the templates that the dumps start
   (Hammer_spec_stats).  The output is split at the lines
   "local_facts: <part>" the file prints; check-local-facts.sh compares the
   facts with local_facts.expected and asserts on the output and on the
   dumped problems.  A dump starts from a fresh translation state, so no
   Hammer_cleanup is needed between them. *)

From Hammer Require Import Hammer.
Require Import spec_defs chain_defs.

(* An index that computes to a constructor: S n + m is S (n + m). *)
Inductive app3 : nat -> Set :=
| a3z : app3 0
| a3s : forall n, app3 n -> app3 (S n).

(* Three constructors at S n that share their payload P n: past the
   survivor bound, P n is the fact. *)
Inductive tri : nat -> Set :=
| t0 : tri 0
| t1 : forall n, P n -> tri (S n)
| t2 : forall n, P n -> tri (S n)
| t3 : forall n, P n -> tri (S n).

(* A field whose type is a function of the solved index: at J k y both
   fields are solved, and at J (S k) 1 the guard of the field stays at
   Tn (S k), which computes to nat. *)
Definition Tn (n : nat) : Type := match n with 0 => bool | S _ => nat end.
Inductive J : forall n, Tn n -> Prop :=
| mkJ : forall n (x : Tn n), P n -> J n x.

(* A family whose fields have function types of its parameter, which the
   template at a parameter nat -> nat lifts: at a variable index nothing is
   solved, the template is dropped and with it the lifts; at 0 its lifts
   come with the fact. *)
Inductive lifted (A : Type) : nat -> Type :=
| lz : (A -> bool) -> lifted A 0
| ls : forall n, (bool -> A) -> lifted A (S n).

(* A family whose field's type is a function of its parameters and of a
   field: the template at bool and true lifts fun x => (x + m, true), which
   fun x => (x + 3, true) is an instance of.  At a variable index nothing is
   solved and the lift is dropped with the template, and no later lift is
   linked to it. *)
Parameter Q : forall A : Type, (nat -> nat * A) -> Prop.
Inductive wq (A : Type) (a : A) : nat -> Prop :=
| wq0 : forall m : nat, Q A (fun x : nat => (x + m, a)) -> wq A a 0
| wqS : forall n, wq A a (S n).

(* A family with no parameter whose field's type holds the closed function
   fun _ => nat: the template at a variable index lifts the function in the
   context of the index, as the generic inverse of the family does, solves
   nothing and is dropped, and the generic inverse lifts the function
   again, linked to the closed lift of fun _ => nat, as with the switch
   unset. *)
Inductive tl : Type := tl1 : dpair nat (fun _ => nat) -> nat -> tl | tl2.
Inductive Ptl : tl -> Prop :=
| ptl1 : forall d, Ptl (tl1 d 0)
| ptl2 : Ptl tl2.

(* A family of a module, for its name in the name of a fact. *)
Module LfMod.
Inductive lfam : nat -> Set :=
| lf0 : lfam 0
| lf1 : forall n, lfam (S n).
End LfMod.

(* Globals of a family type, at which a hypothesis has a fact: an
   assumption, and an opaque constant, whose definition, with no body, is
   that of a hypothesis.  A global has no fact. *)
Parameter gfin : fin 2.
Lemma gfin_opaque : fin 2.
Proof. exact (F1 1). Qed.

(* A family whose only index is a type, at no data position: no fact. *)
Inductive isT : Type -> Prop :=
| isTn : isT nat.

(* A Prop-sorted family with no parameter and no index, whose generic
   inverse states nothing of its two constructors: no fact. *)
Inductive two_p : Prop :=
| tp1 : two_p
| tp2 : two_p.

(* A family one of whose constructors clashes at k 0 through k = S j
   alone: clp0 survives at any k without the equality, clp1 clashes. *)
Inductive clp : nat -> nat -> Prop :=
| clp0 : forall n, P n -> clp n 0
| clp1 : clp 0 0.

(* A family whose parameter is an index of a family at a parameter: at
   Qp a t, with t equal to mkTp (0 + a) true, the constructor qp is
   matched at mkTp a b, whose parameters are those of the equality's
   side when 0 + a = a. *)
Inductive Tp (n : nat) : Type := mkTp : bool -> Tp n.
Inductive Qp (n : nat) : Tp n -> Prop := qp : forall b, Qp n (mkTp n b).

(* A family of twelve constructors, one for each value of its first index,
   and a family of trees whose leaves alone are in F8. *)
Inductive E12 : Set :=
| g0 | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8 | g9 | g10 | g11.
Inductive B12 : E12 -> nat -> Prop :=
| b0 : forall n, P n -> B12 g0 n
| b1 : forall n, P n -> B12 g1 n
| b2 : forall n, P n -> B12 g2 n
| b3 : forall n, P n -> B12 g3 n
| b4 : forall n, P n -> B12 g4 n
| b5 : forall n, P n -> B12 g5 n
| b6 : forall n, P n -> B12 g6 n
| b7 : forall n, P n -> B12 g7 n
| b8 : forall n, P n -> B12 g8 n
| b9 : forall n, P n -> B12 g9 n
| b10 : forall n, P n -> B12 g10 n
| b11 : forall n, P n -> B12 g11 n.
Inductive o8t : Set :=
| l8 : o8t
| o8 : o8t -> o8t -> o8t -> o8t -> o8t -> o8t -> o8t -> o8t -> o8t.
Inductive F8 : o8t -> Prop := f8 : F8 l8.

(* A family whose constructor BlkHiddenOne is blacklisted below: its
   inventory is incomplete, and h : blk_mark 1 has no fact, not $false. *)
Inductive blk_mark : nat -> Prop :=
| BlkVisibleZero : blk_mark 0
| BlkHiddenOne : blk_mark 1.

Test Hammer LocalFacts.
Set Hammer Predictions 16.

(* Default: the problems before the switch is ever set. *)
Goal True. idtac "local_facts: default". Abort.
Hammer_spec_stats.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-default-finS.p". Abort.
Goal forall k m (e : k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-default-eq.p". Abort.
Goal forall k (h : lifted (nat -> nat) k), True.
Proof. intros. hammer_dump "lf-default-lifted.p". Abort.
Hammer_spec_stats.

(* The facts of the fixtures, each named for what it pins. *)
Set Hammer LocalFacts.
Goal True. idtac "local_facts: facts". Abort.
Hammer_spec_stats.
(* P i, the equation of h and the shared witnesses in one fact *)
Goal forall i (h : packet i), P i.
Proof. intros. hammer_dump "lf-packet.p". Abort.
(* one survivor, no field: v = vnil(A) *)
Goal forall A (v : vec A 0), v = vnil A.
Proof. intros. hammer_dump "lf-vec0.p". Abort.
(* vcons at the solved n, the typing of n stated by the problem *)
Goal forall A n (v : vec A (S n)), v = vcons A n (vhd A n v) (vtl A n v).
Proof. intros. hammer_dump "lf-vecS.p". Abort.
(* one survivor of ev at 2, n := 0 *)
Goal forall (h : ev 2), ev 0.
Proof. intros. hammer_dump "lf-ev2.p". Abort.
(* the one constructor of the dependent pair *)
Goal forall (p : dpair nat fin), exists a b, p = dp nat fin a b.
Proof. intros. hammer_dump "lf-dpair.p". Abort.
(* the full disjunction of fin at S n *)
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-finS.p". Abort.
(* no survivor *)
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "lf-fin0.p". Abort.
(* a stuck residual, k = f(n, m) *)
Goal forall k (h : appf k), exists n m, k = f n m.
Proof. intros. hammer_dump "lf-appf.p". Abort.
(* a computed index *)
Goal forall n m (h : app3 (S n + m)), True.
Proof. intros. hammer_dump "lf-app3.p". Abort.
(* the equality e specializes fin at k to fin at S m *)
Goal forall k m (e : k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq.p". Abort.
(* three survivors past the bound: their common payload *)
Goal forall n (h : tri (S n)), P n.
Proof. intros. hammer_dump "lf-tri.p". Abort.
(* two and sixteen inhabitants of fin at S n, primed and with digits *)
Goal forall n (h h' : fin (S n)), True.
Proof. intros. hammer_dump "lf-two.p". Abort.
Goal forall n (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    : fin (S n)), True.
Proof. intros. hammer_dump "lf-sixteen.p". Abort.
(* mkJ: both fields solved by hypotheses, and a solved field whose guard
   stays at its uncomputed type *)
Goal forall k (y : Tn k) (h : J k y), P k.
Proof. intros. hammer_dump "lf-J.p". Abort.
Goal forall k (h : J (S k) (1 : nat)), P (S k).
Proof. intros. hammer_dump "lf-J-computed.p". Abort.
(* a family of a module *)
Goal forall n (m : LfMod.lfam (S n)), True.
Proof. intros. hammer_dump "lf-module.p". Abort.
(* the hypothesis h of fin 2 has its fact, the globals of fin 2 none *)
Goal forall (h : fin 2), h = gfin \/ h = gfin_opaque.
Proof. intros. hammer_dump "lf-global.p". Abort.
Hammer_spec_stats.

(* Controls with no fact: no index, a local definition, an equality, a
   function, an index that is a type, a family whose inverse states
   nothing, the hypothesis left in the conclusion, and a section variable
   that a diagnostic translates. *)
Goal True. idtac "local_facts: controls". Abort.
Hammer_spec_stats.
Goal forall A (n : nat) (l : list A), True.
Proof. intros. hammer_dump "lf-noindex.p". Abort.
Goal forall (n : nat) (g : nat -> nat), n = n.
Proof.
  intros n g. set (d := F1 n). assert (e : n = n) by reflexivity.
  hammer_dump "lf-def-eq-fun.p".
Abort.
Goal forall (h : isT bool), True.
Proof. intros. hammer_dump "lf-type-index.p". Abort.
Goal forall (q : two_p), True.
Proof. intros. hammer_dump "lf-states-nothing.p". Abort.
Hammer_spec_stats.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. hammer_dump "lf-scope-on.p". Abort.
Goal forall k (h : lifted (nat -> nat) k), True.
Proof. intros. hammer_dump "lf-lifted-on.p". Abort.
Goal forall (h : lifted (nat -> nat) 0), True.
Proof. intros. hammer_dump "lf-lifted0-on.p". Abort.
Goal forall k (h : wq bool true k), Q bool (fun x : nat => (x + 3, true)).
Proof. intros. hammer_dump "lf-wq-on.p". Abort.
Goal forall z (h : Ptl z), False.
Proof. intros. hammer_dump "lf-ptl-on.p". Abort.
(* The section variable hh is a hypothesis of every goal of the section.
   hammer_transl registers it and translates the conjecture alone; the
   diagnostic Hammer_dump_transl then translates hh with no registration,
   and hh has no fact there.  The dump of a goal registers it again, and
   there it has its fact. *)
Section LfSec.
Variable hh : fin 3.
Goal True. Proof. hammer_transl. Abort.
Hammer_dump_transl "hh" "lf-section-diag.p".
Goal True. Proof. hammer_dump "lf-section.p". Abort.
End LfSec.
Hammer_spec_stats.
Add Search Blacklist "BlkHiddenOne".
Goal forall (h : blk_mark 1), False.
Proof. intros. hammer_dump "lf-blacklisted.p". Abort.
Remove Search Blacklist "BlkHiddenOne".
Goal forall (h : blk_mark 1), False.
Proof. intros. hammer_dump "lf-blk-visible.p". Abort.

(* Invariance: the fact of fin at S n at 16 and 256 predictions, with and
   without fin among the premises (the predictions printed), and with the
   guards stated and under Hammer ClosureGuards. *)
Goal True. idtac "local_facts: invariance". Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. predict 16. hammer_dump "lf-pred16.p". Abort.
Goal forall n (h : fin (S n))
    (e : forall l : list bool, List.rev (List.rev l) = l),
    List.length (List.rev (@nil nat)) = 0.
Proof. intros. predict 16. hammer_dump "lf-nodecl.p". Abort.
Set Hammer Predictions 256.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-pred256.p". Abort.
Set Hammer Predictions 16.
Unset Hammer InversionGuardOmission.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-guarded.p". Abort.
Goal forall i (h : packet i), P i.
Proof. intros. hammer_dump "lf-guarded-packet.p". Abort.
Goal forall (x : fin 0), False.
Proof. intros. hammer_dump "lf-guarded-fin0.p". Abort.
Set Hammer InversionGuardOmission.
Set Hammer ClosureGuards.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-closure.p". Abort.
Goal forall i (h : packet i), P i.
Proof. intros. hammer_dump "lf-closure-packet.p". Abort.
Goal forall (h : ev 2), ev 0.
Proof. intros. hammer_dump "lf-closure-ev2.p". Abort.
Unset Hammer ClosureGuards.

(* The bounds at their boundaries, each over it and at it: the work of
   fin (S n), 62 term nodes; its size, 27 nodes; its 2 estimated clauses
   against the cap; and the three survivors of tri.  The factor 0 allows
   no clause, and 1 the clauses of the generic inverse at S n, which are
   at least 2. *)
Goal True. idtac "local_facts: limits". Abort.
Hammer_spec_stats.
(* The work of fin (S n) is charged in three steps.  First the
   declarations, before a template is started: the declared types of F1,
   forall n : nat, fin (S n), 7 nodes, and of FS, forall n : nat, fin n ->
   fin (S n), 11, and the index S n, 3, so 21.  Then the matches
   (Spec_rules.visit_work), 40: the atom $HasType(X, fin(i)) of the
   template, 7, and for each of the two branches the target S n, 2, the
   index pattern S m, 2, the spine, F1(m) 3 and FS(m, y) 5, and the guards
   of the fields, $HasType(m, nat) 5 in each and $HasType(y, fin(m)) 7 in
   FS.  Last the typing of n, solved in both, 1.  So at 20 no template is
   started, at 21 one is and the matches stop it, at 61 the typing of n
   stops it, and at 62 there is the fact. *)
Hammer_spec_limits "hyp_work" 20.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-work-decl-over.p". Abort.
Hammer_spec_stats.
Hammer_spec_limits "hyp_work" 21.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-work-decl-at.p". Abort.
Hammer_spec_stats.
Hammer_spec_limits "hyp_work" 61.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-work-over.p". Abort.
Hammer_spec_limits "hyp_work" 62.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-work-at.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_size" 26.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-size-over.p". Abort.
Hammer_spec_limits "hyp_size" 27.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-size-at.p". Abort.
Hammer_spec_limits "hyp_size" 4096.
Hammer_spec_limits "hyp_clause_cap" 1.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-cap-over.p". Abort.
Hammer_spec_limits "hyp_clause_cap" 2.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-cap-at.p". Abort.
Hammer_spec_limits "hyp_clause_cap" 256.
Hammer_spec_limits "hyp_clause_factor" 0.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-factor-over.p". Abort.
Hammer_spec_limits "hyp_clause_factor" 1.
Goal forall n (h : fin (S n)), True.
Proof. intros. hammer_dump "lf-factor-at.p". Abort.
Hammer_spec_limits "hyp_clause_factor" 4.
Hammer_spec_limits "hyp_survivors" 3.
Goal forall n (h : tri (S n)), P n.
Proof. intros. hammer_dump "lf-survivors-at.p". Abort.
Hammer_spec_limits "hyp_survivors" 2.

(* Off and on again: unset, the problems without the facts; set again,
   those of the first time it was set. *)
Unset Hammer LocalFacts.
Goal True. idtac "local_facts: off". Abort.
Hammer_spec_stats.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-off-finS.p". Abort.
Hammer_spec_stats.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. hammer_dump "lf-scope-off.p". Abort.
Goal forall k m (e : k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-off-eq.p". Abort.
Goal forall k (h : lifted (nat -> nat) k), True.
Proof. intros. hammer_dump "lf-off-lifted.p". Abort.
Goal forall (h : lifted (nat -> nat) 0), True.
Proof. intros. hammer_dump "lf-off-lifted0.p". Abort.
Goal forall k (h : wq bool true k), Q bool (fun x : nat => (x + 3, true)).
Proof. intros. hammer_dump "lf-off-wq.p". Abort.
Goal forall z (h : Ptl z), False.
Proof. intros. hammer_dump "lf-off-ptl.p". Abort.
Goal forall n (h : tri (S n)), P n.
Proof. intros. hammer_dump "lf-off-tri.p". Abort.
Goal forall A (n : nat) (l : list A), True.
Proof. intros. hammer_dump "lf-off-noindex.p". Abort.
Goal forall (n : nat) (g : nat -> nat), n = n.
Proof.
  intros n g. set (d := F1 n). assert (e : n = n) by reflexivity.
  hammer_dump "lf-off-def-eq-fun.p".
Abort.
Goal forall i (h : packet i), P i.
Proof. intros. hammer_dump "lf-off-packet.p". Abort.
Set Hammer LocalFacts.
Goal True. idtac "local_facts: on". Abort.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "lf-on-finS.p". Abort.
Unset Hammer LocalFacts.

(* The unconditional equalities of the context: each one whose carrier is
   a data type, with the switch set again.  An equality before or after
   the hypothesis, in either orientation, under an implication (not used),
   consulted only in a trial that clashes, two at one constant, a cycle, a
   side that is no constructor, equalities at a function and at a
   proposition (not collected), and the identification of the parameters
   of two constructors through a second equality. *)
Set Hammer LocalFacts.
Goal True. idtac "local_facts: equalities". Abort.
Hammer_spec_stats.
Goal forall k m (h : fin k) (e : k = S m), True.
Proof. intros. hammer_dump "lf-eq-after.p". Abort.
Goal forall k m (e : S m = k) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-sym.p". Abort.
Goal forall (A : Prop) k m (e : A -> k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-impl.p". Abort.
(* clp0 survives with no equality consulted, clp1 clashes through e: the
   fact is that of clp0, named after e; without e, clp1 survives too *)
Goal forall k j (h : clp k 0) (e : k = S j), P k.
Proof. intros. hammer_dump "lf-eq-clash.p". Abort.
Goal forall k (h : clp k 0), P k \/ k = 0.
Proof. intros. hammer_dump "lf-eq-clash-none.p". Abort.
(* fin at 0 through e: $false, from a context that is contradictory *)
Goal forall k (e : k = 0) (h : fin k), False.
Proof. intros. hammer_dump "lf-eq-fin0.p". Abort.
(* the first of two equalities for k is consulted, the second not *)
Goal forall k m (e1 : k = S m) (e2 : k = S (S m)) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-two.p". Abort.
(* k = S j and j = S k: no replacement goes round the cycle *)
Goal forall k j (e1 : k = S j) (e2 : j = S k) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-cycle.p". Abort.
(* n + m is no constructor: k stays stuck *)
Goal forall k n m (e : k = n + m) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-plus.p". Abort.
(* sides that mention other hypotheses: k = S (n + m) *)
Goal forall k n m (e : k = S (n + m)) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-hyps.p". Abort.
(* the identification of parameters: b is solved to true through e and
   e2, and with e alone the equation of the two constructors is left, b a
   witness, 0 + a as written *)
Goal forall a (t : Tp a) (e : t = mkTp (0 + a) true) (e2 : 0 + a = a)
    (h : Qp a t), True.
Proof. intros. hammer_dump "lf-eq-params.p". Abort.
Goal forall a (t : Tp a) (e : t = mkTp (0 + a) true) (h : Qp a t), True.
Proof. intros. hammer_dump "lf-eq-params-residual.p". Abort.
(* Repeated facts of proof hypotheses: of ev 2 and of ev k with k = 2 the
   same, the earlier kept; of two hypotheses of ev 2 the outermost kept,
   in both orders of their names; of two data hypotheses both kept, of
   fin (S n), which name them, and of tri (S n), the same P n. *)
Goal forall (h1 : ev 2) k (e : k = 2) (h2 : ev k), True.
Proof. intros. hammer_dump "lf-dedup-eq.p". Abort.
Goal forall (ha hb : ev 2), True.
Proof. intros. hammer_dump "lf-dedup-ab.p". Abort.
Goal forall (hb ha : ev 2), True.
Proof. intros. hammer_dump "lf-dedup-ba.p". Abort.
Goal forall n (ha hb : fin (S n)), True.
Proof. intros. hammer_dump "lf-dedup-data.p". Abort.
Goal forall n (ha hb : tri (S n)), P n.
Proof. intros. hammer_dump "lf-dedup-data-common.p". Abort.
Hammer_spec_stats.
(* The work of fin k with e : k = S m.  The declarations: the declared
   types of F1 and FS, 7 and 11 nodes, the index k, 1, and the sides of e,
   k and S m, 1 and 3, read once, so 23.  The matches
   (Spec_rules.visit_work): the atom, 7, and for each of the two branches
   the target k at its unfolding by e, S m, 2, the index pattern, 2, the
   spine, 3 and 5, and the guards, 5 and 12, so 7 + 12 + 21 = 40.  The
   typing of m, solved in both, 1.  So 64 in all: at 63 no fact, at 64 the
   fact.  The equalities at a function and at a proposition are not
   collected and cost nothing; the equality 0 = 0 is collected, reaches no
   target and costs its sides in the declarations alone, 2: at 65 no fact,
   at 66 the fact. *)
Hammer_spec_limits "hyp_work" 63.
Goal forall k m (e : k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-work-over.p". Abort.
Hammer_spec_limits "hyp_work" 64.
Goal forall k m (e : k = S m) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-work-at.p". Abort.
Goal forall k m (e : k = S m) (g : nat -> nat) (eg : g = S) (A B : Prop)
    (ep : A = B) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-work-uncollected.p". Abort.
Hammer_spec_limits "hyp_work" 65.
Goal forall k m (e : k = S m) (ez : 0 = 0) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-work-unused.p". Abort.
Hammer_spec_limits "hyp_work" 66.
Goal forall k m (e : k = S m) (ez : 0 = 0) (h : fin k), True.
Proof. intros. hammer_dump "lf-eq-work-unused-at.p". Abort.
(* The work of hb : B12 g1 k next to three equalities x_i = S y_i that no
   target reaches.  The declarations: the declared types of the twelve
   constructors, forall n : nat, P n -> B12 g_i n, 11 nodes each, 132, the
   indices g1 and k, 2, and the sides of the equalities, 1 and 3 each, 12,
   so 146.  The matches: the atom B12(i, j), 5, and for each of the twelve
   branches the targets g1 and k, 2, the index patterns, 2, the guard
   $HasType(n, nat), 5, and the payload P n, 3, so 5 + 12 * 12 = 149.
   The typing of k, solved in b1, 1.  So 296 in all: at 295 no fact, at
   296 the fact P k.  Counted in the match of every constructor, the sides
   of the equalities, 1 and 2 as patterns, would add 12 * 3 * 3 = 108. *)
Hammer_spec_limits "hyp_work" 295.
Goal forall (x1 y1 x2 y2 x3 y3 : nat) (q1 : x1 = S y1) (q2 : x2 = S y2)
    (q3 : x3 = S y3) k (hb : B12 g1 k), True.
Proof. intros. hammer_dump "lf-eq-work-many-over.p". Abort.
Hammer_spec_limits "hyp_work" 296.
Goal forall (x1 y1 x2 y2 x3 y3 : nat) (q1 : x1 = S y1) (q2 : x2 = S y2)
    (q3 : x3 = S y3) k (hb : B12 g1 k), True.
Proof. intros. hammer_dump "lf-eq-work-many-at.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
(* h : F8 k1 next to k_i = o8 k_(i+1) ... k_(i+1), i = 1 ... 21: each
   equality is read once, 18 nodes, but the target k1 unfolds to
   (8 ^ 22 - 1) / 7 nodes, past every bound, which the count saturates at
   once: no fact, for the work. *)
Goal forall (k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19
    k20 k21 k22 : o8t)
    (e1 : k1 = o8 k2 k2 k2 k2 k2 k2 k2 k2)
    (e2 : k2 = o8 k3 k3 k3 k3 k3 k3 k3 k3)
    (e3 : k3 = o8 k4 k4 k4 k4 k4 k4 k4 k4)
    (e4 : k4 = o8 k5 k5 k5 k5 k5 k5 k5 k5)
    (e5 : k5 = o8 k6 k6 k6 k6 k6 k6 k6 k6)
    (e6 : k6 = o8 k7 k7 k7 k7 k7 k7 k7 k7)
    (e7 : k7 = o8 k8 k8 k8 k8 k8 k8 k8 k8)
    (e8 : k8 = o8 k9 k9 k9 k9 k9 k9 k9 k9)
    (e9 : k9 = o8 k10 k10 k10 k10 k10 k10 k10 k10)
    (e10 : k10 = o8 k11 k11 k11 k11 k11 k11 k11 k11)
    (e11 : k11 = o8 k12 k12 k12 k12 k12 k12 k12 k12)
    (e12 : k12 = o8 k13 k13 k13 k13 k13 k13 k13 k13)
    (e13 : k13 = o8 k14 k14 k14 k14 k14 k14 k14 k14)
    (e14 : k14 = o8 k15 k15 k15 k15 k15 k15 k15 k15)
    (e15 : k15 = o8 k16 k16 k16 k16 k16 k16 k16 k16)
    (e16 : k16 = o8 k17 k17 k17 k17 k17 k17 k17 k17)
    (e17 : k17 = o8 k18 k18 k18 k18 k18 k18 k18 k18)
    (e18 : k18 = o8 k19 k19 k19 k19 k19 k19 k19 k19)
    (e19 : k19 = o8 k20 k20 k20 k20 k20 k20 k20 k20)
    (e20 : k20 = o8 k21 k21 k21 k21 k21 k21 k21 k21)
    (e21 : k21 = o8 k22 k22 k22 k22 k22 k22 k22 k22)
    (h : F8 k1), True.
Proof. intros. hammer_dump "lf-eq-work-unfolding.p". Abort.
Unset Hammer LocalFacts.

(* Chains: below the one survivor of a layer, the layers of its recursive
   fields that descend, breadth-first, within the layer budget and the
   bounds of the whole fact.  The first count of templates is that of the
   last eight dumps of the equalities, one each; then one for each
   hypothesis of a family, and one more for a sibling family whose entry
   is offered a layer: odd for h : evn, kept, and evn for g : odd, whose
   layer at k has no record and leaves nothing. *)
Set Hammer LocalFacts.
Goal True. idtac "local_facts: chains". Abort.
Hammer_spec_stats.
(* ev(S(S(n))) retained, then ev(n); ev at n has two survivors and no
   record, and ends the chain *)
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4.p". Abort.
(* ev at 3, then at 1, where nothing survives: $false *)
Goal forall (h : ev 5), False.
Proof. intros. hammer_dump "lf-ev5.p". Abort.
(* the second layer, at k, is matched through e alone *)
Goal forall k m (e : k = S (S m)) (h : ev (S (S k))), ev m.
Proof. intros. hammer_dump "lf-ev-eq.p". Abort.
(* two sibling fields, tw (S a) b and tw b (S a), each one layer with a
   witness at which nothing descends *)
Goal forall a b (h : tw (S (S a)) (S b)), True.
Proof. intros. hammer_dump "lf-tw.p". Abort.
(* gw false at S k: gw1 and gw2 survive, attached, not descended into *)
Goal forall k (h : gw true (S (S k))), True.
Proof. intros. hammer_dump "lf-gw.p". Abort.
(* nd at a fresh witness m: no descent *)
Goal forall k (h : nd (S k)), True.
Proof. intros. hammer_dump "lf-nd.p". Abort.
(* the subject of the second layer is the field of the first *)
Goal forall A k (v : vec A (S (S k))), True.
Proof. intros. hammer_dump "lf-vec2.p". Abort.
(* the mutual chain evn, odd; then cold and warm caches, in both orders *)
Goal forall k (h : evn (S (S k))), True.
Proof. intros. hammer_dump "lf-evn.p". Abort.
Goal forall k (g : odd (S k)), True.
Proof. intros. hammer_dump "lf-odd.p". Abort.
Goal forall k (g : odd (S k)) (h : evn (S (S k))), True.
Proof. intros. hammer_dump "lf-odd-evn.p". Abort.
Goal forall k (h : evn (S (S k))) (g : odd (S k)), True.
Proof. intros. hammer_dump "lf-evn-odd.p". Abort.
(* the mutual data chain evl, odl, at nat -> nat *)
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "lf-evl.p". Abort.
Hammer_spec_stats.
(* The layer budget: tw with two layers, the second sibling left
   unexpanded; one layer, no sibling template. *)
Hammer_spec_limits "hyp_layers" 2.
Goal forall a b (h : tw (S (S a)) (S b)), True.
Proof. intros. hammer_dump "lf-tw-layers2.p". Abort.
Hammer_spec_limits "hyp_layers" 1.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-layers1.p". Abort.
Goal forall k m (e : k = S (S m)) (h : ev (S (S k))), ev m.
Proof. intros. hammer_dump "lf-ev-eq-layers1.p". Abort.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "lf-evl-layers1.p". Abort.
Hammer_spec_limits "hyp_layers" 8.
Hammer_spec_stats.
(* Cutoffs.  The work of ev at S (S (S (S n))) is charged layer by layer.
   The first: the declared types of ev0, ev 0, 3 nodes, and of evSS,
   forall n : nat, ev n -> ev (S (S n)), 13, and the index, 9, so 25; the
   matches, the atom ev(i), 3, the target S (S (S (S n))), 5, for each of
   the two branches, the index patterns O and S (S m), 1 and 3, and the
   guard $HasType(m, nat), 5, and payload ev(m), 3, of evSS, so 25; 50 in
   all.  The second, at S (S n): the matches, 3 + 2 * 3 + 1 + 3 + 5 + 3 =
   21, and the typing of n, solved, 1, so 22.  The third, at n: 3 + 2 * 1
   + 1 + 3 + 5 + 3 = 17, with no solution.  So at 49 no fact, at 71 the
   fact of one layer, at 72 that of two, its third layer refused.  The
   size of the fact of one layer is 19, of two 25; its clauses 2 and 3. *)
Hammer_spec_limits "hyp_work" 49.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-work-root.p". Abort.
Hammer_spec_limits "hyp_work" 71.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-work-2.p". Abort.
Hammer_spec_limits "hyp_work" 72.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-work-at.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_size" 24.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-size-2.p". Abort.
Hammer_spec_limits "hyp_size" 25.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-size-at.p". Abort.
Hammer_spec_limits "hyp_size" 4096.
Hammer_spec_limits "hyp_clause_cap" 2.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-cap-2.p". Abort.
Hammer_spec_limits "hyp_clause_cap" 3.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-ev4-cap-at.p". Abort.
Hammer_spec_limits "hyp_clause_cap" 256.
(* The first layer of evl at nat -> nat and S (S k) is 90 nodes of work;
   the declarations of odl, the declared type of odlS, 21, and the
   parameter nat -> nat, 3, so 24, are charged before its template is
   started, and its layer at S k is 62 more.  So at 113 no template of odl
   is started, and at 175 it is, and dropped with its lift; the fact of
   two layers is of size 99. *)
Hammer_spec_limits "hyp_work" 113.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "lf-evl-work-decl.p". Abort.
Hammer_spec_stats.
Hammer_spec_limits "hyp_work" 175.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "lf-evl-work-2.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_size" 98.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "lf-evl-size-2.p". Abort.
Hammer_spec_limits "hyp_size" 4096.
Hammer_spec_stats.
(* The descent is measured at the unfolding by the equalities: ev at k,
   matched through e1, descends to m, which e2 unfolds, and m to p; e2 is
   consulted by the third layer. *)
Goal forall k m p (e1 : k = S (S m)) (e2 : m = S (S p)) (h : ev (S (S k))),
    ev p.
Proof. intros. hammer_dump "lf-ev-eq2.p". Abort.
(* The second layer of pp leaves out p(True), which the first states. *)
Goal forall n (h : pp True (S (S (S (S n))))), True.
Proof. intros. hammer_dump "lf-pp.p". Abort.
(* The templates of tb and tc, built in that order, are kept as a prefix
   of it: tb at x attaches nothing and is kept with tc at S y, attached;
   tb at S x is attached, and tc at y, built after it, attaches nothing
   and is dropped, as with the layer budget at 2, where it is not
   built. *)
Goal forall x y (h : ta (nat -> nat) (S x) (S (S y))), True.
Proof. intros. hammer_dump "lf-ta-later.p". Abort.
Goal forall x y (h : ta (nat -> nat) (S (S x)) (S y)), True.
Proof. intros. hammer_dump "lf-ta-first.p". Abort.
Hammer_spec_limits "hyp_layers" 2.
Goal forall x y (h : ta (nat -> nat) (S (S x)) (S y)), True.
Proof. intros. hammer_dump "lf-ta-first-layers2.p". Abort.
Hammer_spec_limits "hyp_layers" 1.
Goal forall x y (h : ta (nat -> nat) (S x) (S (S y))), True.
Proof. intros. hammer_dump "lf-ta-later-layers1.p". Abort.
Hammer_spec_limits "hyp_layers" 8.
Unset Hammer LocalFacts.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "lf-off-ev4.p". Abort.
(* The parameters of a recursive field are those of the hypothesis up to
   the names of their bound variables: ql at fun y => y > 0 has two
   layers, and nl, whose field is at fun y => Q (S y) and not at the
   parameter of the hypothesis, one.  An equality eq A put for a parameter
   and applied in a field is an atom of the clause estimate: the fact of
   r2 nat eq l nil is l = nil, and that of ql nat (eq 0) (n :: nil)
   states 0 = n as the atom of =.  The families are declared here, after
   the other dumps, whose premises they would otherwise be among. *)
Inductive ql (A : Type) (Q : A -> Prop) : list A -> Prop :=
| qlnil : ql A Q nil
| qlcons : forall x l, Q x -> ql A Q l -> ql A Q (x :: l).
Inductive nl (Q : nat -> Prop) : nat -> Prop :=
| nl0 : nl Q 0
| nlS : forall n, nl (fun y => Q (S y)) n -> nl Q (S n).
Inductive r2 (A : Type) (R : A -> A -> Prop) : list A -> list A -> Prop :=
| r2nil : r2 A R nil nil
| r2cons : forall x y l l', R x y -> r2 A R l l' ->
    r2 A R (x :: l) (y :: l').
Set Hammer LocalFacts.
Goal forall l (h : ql nat (fun y => y > 0) (1 :: 2 :: l)), True.
Proof. intros. hammer_dump "lf-ql.p". Abort.
Goal forall n (h : nl (fun y => y > 0) (S (S n))), True.
Proof. intros. hammer_dump "lf-nl.p". Abort.
Goal forall (l : list nat) (h : r2 nat eq l nil), True.
Proof. intros. hammer_dump "lf-r2-eq.p". Abort.
Goal forall n (h : ql nat (eq 0) (n :: nil)), True.
Proof. intros. hammer_dump "lf-ql-eq.p". Abort.
Unset Hammer LocalFacts.

(* A family whose field's type applies its parameter F to a field y: the
   template of Psel at fun x => match x with sel1 => nat | sel2 => bool end
   reduces the application, so that the type of the field is an arrow type
   whose domain is a match on sel, solves nothing and is dropped.  Nothing
   else the problem translates is an arrow type at a match on sel, and the
   diagnostic Hammer_dump_transl, which keeps the translation state the
   dump left, translates rt_arrow at the arrow type nat -> bool after it:
   with the switch set as with it unset, that delivers no theory of sel.
   The families are declared here, after the other dumps, whose premises
   they would otherwise be among. *)
Inductive sel : Set := sel1 | sel2.
Inductive Psel (F : sel -> Type) : nat -> Prop :=
| psel0 : forall y, (F y -> bool) -> Psel F 0
| pselS : forall n, Psel F (S n).
Parameter Rt : Type -> Prop.
Parameter rt_arrow : Rt (nat -> bool).
Set Hammer LocalFacts.
Goal forall k
    (h : Psel (fun x => match x with sel1 => nat | sel2 => bool end) k),
  True.
Proof. intros. hammer_dump "lf-psel-on.p". Abort.
Hammer_dump_transl "rt_arrow" "lf-psel-on-diag.p".
Unset Hammer LocalFacts.
Goal forall k
    (h : Psel (fun x => match x with sel1 => nat | sel2 => bool end) k),
  True.
Proof. intros. hammer_dump "lf-off-psel.p". Abort.
Hammer_dump_transl "rt_arrow" "lf-off-psel-diag.p".
