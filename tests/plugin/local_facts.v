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
Require Import spec_defs.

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
(* the equality e is not used: fin at k is not specialized *)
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

(* Off and on again: unset, the problems of the default; set again, those
   of the first time it was set. *)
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
