(* Translation-shape harness for the bounds on guard expansion.  The Makefile
   compiles this file twice, under two stack limits, redirecting the output
   and the decision log (COQHAMMER_STAGE_R_LOG) of each compilation to files
   of its own; check-guard-expansion-bounds.sh asserts on them.

   An enumeration, subset or empty type has its guard stated by its
   expansion.  An instance whose expansion is cyclic, or holds more symbols
   than the budget, takes the regular representation everywhere: the typing
   atom at its guards, its constructors in terms, its matches and its
   structural axioms.  The bundle of each declaration is printed after a line
   "guard_bounds: <part> <declaration>", which the checker splits the output
   at.  The part "on" is translated with every option at its default; the
   parts "ab" and "ba" translate the two families of one cycle, each part
   starting from a different family; the part "prim" translates literals of
   primitive integers.  Hammer_transl keeps its caches across calls, so the
   parts are separated by Hammer_cleanup. *)

From Hammer Require Import Hammer.
From Corelib Require Import PrimInt63.

(* A cycle through a proof payload: the guard of [rollE]'s field mentions
   [loopE] itself. *)
Inductive loopE : Set :=
| baseE : loopE
| rollE : (exists _ : loopE, True) -> loopE.
Parameter le0 : loopE.
Definition lrolled : loopE := rollE (ex_intro _ baseE I).
Definition lbase (x : loopE) : bool :=
  match x with baseE => true | rollE _ => false end.

(* Two families on one cycle through their proof payloads. *)
Inductive cycA : Set :=
| a0 : cycA
| a1 : (exists _ : cycB, True) -> cycA
with cycB : Set :=
| b0 : cycB
| b1 : (exists _ : cycA, True) -> cycB.
Definition ab (x : cycA) (y : cycB) : bool := true.
Definition ba (y : cycB) (x : cycA) : bool := true.
Definition ca1 : cycA := a1 (ex_intro _ b0 I).
Definition cb1 : cycB := b1 (ex_intro _ a0 I).
Definition isa0 (x : cycA) : bool :=
  match x with a0 => true | a1 _ => false end.
Definition isb0 (y : cycB) : bool :=
  match y with b0 => true | b1 _ => false end.

(* A predicate parameter.  Instantiated with a refinement, the instance is a
   subset whose payload holds the expansion of the refinement; instantiated
   with a payload past the budget, the same declaration is regular. *)
Inductive pbox (P : nat -> Prop) : Set := pb : forall n, P n -> pbox P.
Parameter pnest : pbox (fun n => exists s : {m : nat | m < n}, proj1_sig s = 0).

(* A chain of enumerations, each with two payloads over the one below: the
   expansion of [E<k+1>] holds that of [E<k>] twice. *)
Inductive E0 : Set := e0a | e0b.
Inductive E1 : Set :=
  c1 : (exists x : E0, x = x) -> (exists x : E0, True) -> E1.
Inductive E2 : Set :=
  c2 : (exists x : E1, x = x) -> (exists x : E1, True) -> E2.
Inductive E3 : Set :=
  c3 : (exists x : E2, x = x) -> (exists x : E2, True) -> E3.
Inductive E4 : Set :=
  c4 : (exists x : E3, x = x) -> (exists x : E3, True) -> E4.
Inductive E5 : Set :=
  c5 : (exists x : E4, x = x) -> (exists x : E4, True) -> E5.
Inductive E6 : Set :=
  c6 : (exists x : E5, x = x) -> (exists x : E5, True) -> E6.
Inductive E7 : Set :=
  c7 : (exists x : E6, x = x) -> (exists x : E6, True) -> E7.
Parameter x6 : E6.
Parameter x7 : E7.
Parameter pheavy :
  pbox (fun n => (exists x : E6, True) /\ (exists y : E6, True)).

(* A subset candidate on a cycle: its payload mentions [usub] itself. *)
Inductive usub : Set := mku : forall n : nat, (exists _ : usub, n = n) -> usub.
Definition ubuild (p : exists _ : usub, 0 = 0) : usub := mku 0 p.
Definition upart : (exists _ : usub, 1 = 1) -> usub := mku 1.
Definition ufield (u : usub) : nat := match u with mku n _ => n end.

(* A parameter instantiated by a lambda which discards its argument, in the
   index pattern of [w].  The conversion of the declaration reduces the
   redexes of [dbl], so the argument of [f] is the sum of 2048 copies of [n],
   of about 8000 symbols: at the instance the pattern is [(fun _ => 0) t] as
   the class is built, far past the budget, and [O] once simplified, which is
   what the expansion emits.  The instance stays an enumeration.  The field
   [f n = f n] mentions the parameter, so the declaration has no verdict of
   its own. *)
Local Abbreviation dbl t := ((fun a : nat => a + a) t).
Inductive W (f : nat -> nat) : nat -> nat -> Set :=
  w : forall n, f n = f n ->
    W f n (f (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl n)))))))))))).
Parameter wtriv : W (fun _ => 0) 0 0.

(* A declaration whose fields do not mention its parameter, past the budget
   at its formal parameter through the index pattern of [ixc] and within it
   at the instances [IxT (fun _ => 0) n 0], whose pattern simplifies to [O].
   The structural axioms of a declaration are stated unless its verdict is a
   subset, and they relate the constructor at distinct indices: an instance
   collapsed to its carrier would equate [ixc (fun _ => 0) 0 1 _] and
   [ixc (fun _ => 0) 1 1 _], and so [0] and [1].  The instances take the
   verdict of the declaration. *)
Inductive IxT (f : nat -> nat) : nat -> nat -> Set :=
  ixc : forall n x : nat, x < 3 ->
    IxT f n (f (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl x)))))))))))).
Lemma ix_lt : 1 < 3. Proof. auto. Qed.
Definition ix0 : IxT (fun _ => 0) 0 0 := ixc (fun _ => 0) 0 1 ix_lt.
Definition ix1 : IxT (fun _ => 0) 1 0 := ixc (fun _ => 0) 1 1 ix_lt.
Definition ixget (t : IxT (fun _ => 0) 0 0) : nat :=
  match t with ixc _ _ x _ => x end.
Parameter ixu : IxT (fun _ => 0) 0 0.

(* A type which occurs as a term in its own payload: the bridge of [L] is
   built while the guard at [L] is expanded, and the expansion of the
   bridge meets that guard again, which [expanding_guards] makes the typing
   atom.  The walk has no edge there: [L] is on no cycle of guards. *)
Inductive L : Set := l0 : L | l1 : inhabited L -> L.
Parameter xl : L.

(* The largest expansions of the extraction fixtures, which stay expanded. *)
Parameter by0 : Byte.byte.
Parameter sb0 : {0 = 0} + {0 <> 0}.
Parameter sg0 : {n : nat | 0 < n}.

Goal True.
  idtac "guard_bounds: on loopE". Hammer_transl "loopE".
  idtac "guard_bounds: on le0". Hammer_transl "le0".
  idtac "guard_bounds: on lrolled". Hammer_transl "lrolled".
  idtac "guard_bounds: on lbase". Hammer_transl "lbase".
  idtac "guard_bounds: on pnest". Hammer_transl "pnest".
  idtac "guard_bounds: on x6". Hammer_transl "x6".
  idtac "guard_bounds: on x7". Hammer_transl "x7".
  idtac "guard_bounds: on pheavy". Hammer_transl "pheavy".
  idtac "guard_bounds: on usub". Hammer_transl "usub".
  idtac "guard_bounds: on ubuild". Hammer_transl "ubuild".
  idtac "guard_bounds: on upart". Hammer_transl "upart".
  idtac "guard_bounds: on ufield". Hammer_transl "ufield".
  idtac "guard_bounds: on wtriv". Hammer_transl "wtriv".
  idtac "guard_bounds: on xl". Hammer_transl "xl".
  idtac "guard_bounds: on IxT". Hammer_transl "IxT".
  idtac "guard_bounds: on ix0". Hammer_transl "ix0".
  idtac "guard_bounds: on ix1". Hammer_transl "ix1".
  idtac "guard_bounds: on ixget". Hammer_transl "ixget".
  idtac "guard_bounds: on ixu". Hammer_transl "ixu".
  idtac "guard_bounds: on by0". Hammer_transl "by0".
  idtac "guard_bounds: on sb0". Hammer_transl "sb0".
  idtac "guard_bounds: on sg0". Hammer_transl "sg0".
  exact I.
Qed.

Hammer_cleanup.
Goal True.
  idtac "guard_bounds: ab ab". Hammer_transl "ab".
  idtac "guard_bounds: ab cycA". Hammer_transl "cycA".
  idtac "guard_bounds: ab cycB". Hammer_transl "cycB".
  idtac "guard_bounds: ab ca1". Hammer_transl "ca1".
  idtac "guard_bounds: ab isa0". Hammer_transl "isa0".
  idtac "guard_bounds: ab cb1". Hammer_transl "cb1".
  idtac "guard_bounds: ab isb0". Hammer_transl "isb0".
  exact I.
Qed.

Hammer_cleanup.
Goal True.
  idtac "guard_bounds: ba ba". Hammer_transl "ba".
  idtac "guard_bounds: ba cycB". Hammer_transl "cycB".
  idtac "guard_bounds: ba cycA". Hammer_transl "cycA".
  idtac "guard_bounds: ba cb1". Hammer_transl "cb1".
  idtac "guard_bounds: ba isb0". Hammer_transl "isb0".
  idtac "guard_bounds: ba ca1". Hammer_transl "ca1".
  idtac "guard_bounds: ba isa0". Hammer_transl "isa0".
  exact I.
Qed.

(* Literals of primitive integers, each converted to a constant of its own.
   The constructors of [pR] are read before the walk of the guard at [pR],
   and those of [pJ], in the payload of [pr1], first by the walk: the
   conversion of [pj1] outlives the walk, and the literal of [pk], converted
   afterwards, gets a name none of the literals of [pj1] has. *)
Inductive pJ : Set :=
| pj0 : pJ
| pj1 :
    (10 = 10 /\ 11 = 11 /\ 12 = 12 /\ 13 = 13 /\
     14 = 14 /\ 15 = 15 /\ 16 = 16 /\ 17 = 17 /\
     18 = 18 /\ 19 = 19 /\ 20 = 20 /\ 21 = 21 /\
     22 = 22 /\ 23 = 23 /\ 24 = 24 /\ 25 = 25)%uint63 -> pJ.
Inductive pR : Set := pr0 : pR | pr1 : (exists x : pJ, True) -> pR.
Definition pk : int := 2%uint63.
Parameter pr : pR.

Hammer_cleanup.
Goal True.
  idtac "guard_bounds: prim pr". Hammer_transl "pr".
  idtac "guard_bounds: prim pk". Hammer_transl "pk".
  idtac "guard_bounds: prim pJ". Hammer_transl "pJ".
  exact I.
Qed.
