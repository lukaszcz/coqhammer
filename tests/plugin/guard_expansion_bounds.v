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
   at.  The file sets Hammer MembershipBridge, which is unset by default.
   The part "on" is translated with every other option at its default; the
   parts "ab" and "ba" translate the two families of one cycle, each part
   starting from a different family; the part "prim" translates literals of
   primitive integers; the parts "off", "ab-off" and "ba-off" translate with
   Hammer MembershipBridge unset, the last two as "ab" and "ba".
   Hammer_transl keeps its caches across calls, so the parts are separated
   by Hammer_cleanup, which also follows every change of a switch: the
   lifted axioms cached under one setting would otherwise be emitted under
   the other. *)

From Hammer Require Import Hammer.
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Strings.Byte.
From Stdlib Require Import Strings.Ascii.

Set Hammer MembershipBridge.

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

(* A type which occurs as a term in its own payload: the payload asks for
   the membership bridge of [L], which holds the expansion of the guard at
   [L], so [L] is on a cycle through its bridge. *)
Inductive L : Set := l0 : L | l1 : inhabited L -> L.
Parameter xl : L.

(* The lifts that the translation mints at every conversion, each an edge of
   the walk.  A cycle through a proposition in term position, the argument
   of [holds], lifted to a symbol [$_prop_] of its own. *)
Inductive holds (P : Prop) : Prop := hold : P -> holds P.
Inductive Lp : Set := lp0 : Lp | lp1 : holds (exists _ : Lp, True) -> Lp.
Parameter lpx : Lp.
Definition lpc : Lp := lp1 (hold _ (ex_intro _ lp0 I)).
Definition lpm (x : Lp) : bool := match x with lp0 => true | lp1 _ => false end.

(* A chain through the same lift: the expansion of [F<k+1>] holds a
   proposition with two guards at [F<k>], lifted anew at each expansion, so
   that the expansion doubles at each link.  [F6] is within the budget and
   [F7] past it. *)
Inductive F0 : Set := f0a | f0b.
Inductive F1 : Set := g1a | g1b : holds (forall x y : F0, x = y) -> F1.
Inductive F2 : Set := g2a | g2b : holds (forall x y : F1, x = y) -> F2.
Inductive F3 : Set := g3a | g3b : holds (forall x y : F2, x = y) -> F3.
Inductive F4 : Set := g4a | g4b : holds (forall x y : F3, x = y) -> F4.
Inductive F5 : Set := g5a | g5b : holds (forall x y : F4, x = y) -> F5.
Inductive F6 : Set := g6a | g6b : holds (forall x y : F5, x = y) -> F6.
Inductive F7 : Set := g7a | g7b : holds (forall x y : F6, x = y) -> F7.
Parameter y6 : F6.
Parameter y7 : F7.

(* Cycles through a let and a cast in a payload, each lifted to a symbol
   [$_let_] or [$_cast_] of its own. *)
Inductive Llet : Set :=
| llet0 : Llet
| llet1 : (let z := exists _ : Llet, True in z) -> Llet.
Parameter xlet : Llet.
Inductive Lcast : Set :=
| lcast0 : Lcast
| lcast1 : ((exists _ : Lcast, True) <: Prop) -> Lcast.
Parameter xcast : Lcast.

(* A let whose value is a type: the translation puts the symbol of the lift
   [$_let_] in place of its variable, whose value [Defhash] holds, so that a
   guard at the variable is the guard at the value.  The expansion of
   [Ha<k+1>] holds that of [Ha<k>] twice: [Ha4] is within the budget and
   [Ha5] past it. *)
Inductive Ha0 : Set := ha0a | ha0b.
Inductive Ha1 : Set :=
  ha1a | ha1b : (let T := Ha0 in forall x y : T, x = y) -> Ha1.
Inductive Ha2 : Set :=
  ha2a | ha2b : (let T := Ha1 in forall x y : T, x = y) -> Ha2.
Inductive Ha3 : Set :=
  ha3a | ha3b : (let T := Ha2 in forall x y : T, x = y) -> Ha3.
Inductive Ha4 : Set :=
  ha4a | ha4b : (let T := Ha3 in forall x y : T, x = y) -> Ha4.
Inductive Ha5 : Set :=
  ha5a | ha5b : (let T := Ha4 in forall x y : T, x = y) -> Ha5.
Parameter xha4 : Ha4.
Parameter xha5 : Ha5.

(* A closed let and a cast whose value is a type, in term position: the
   axiom of the definition of each is the unfolding of a type, which holds
   the expansion of the guard at its value.  [Hl6] and [Hc6] are within the
   budget, [Hl7] and [Hc7] past it. *)
Inductive Hl0 : Set := hl0a | hl0b.
Inductive Hl1 : Set :=
  hl1a | hl1b : (inhabited (let T := Hl0 in T) /\ inhabited (let T := Hl0 in T)) -> Hl1.
Inductive Hl2 : Set :=
  hl2a | hl2b : (inhabited (let T := Hl1 in T) /\ inhabited (let T := Hl1 in T)) -> Hl2.
Inductive Hl3 : Set :=
  hl3a | hl3b : (inhabited (let T := Hl2 in T) /\ inhabited (let T := Hl2 in T)) -> Hl3.
Inductive Hl4 : Set :=
  hl4a | hl4b : (inhabited (let T := Hl3 in T) /\ inhabited (let T := Hl3 in T)) -> Hl4.
Inductive Hl5 : Set :=
  hl5a | hl5b : (inhabited (let T := Hl4 in T) /\ inhabited (let T := Hl4 in T)) -> Hl5.
Inductive Hl6 : Set :=
  hl6a | hl6b : (inhabited (let T := Hl5 in T) /\ inhabited (let T := Hl5 in T)) -> Hl6.
Inductive Hl7 : Set :=
  hl7a | hl7b : (inhabited (let T := Hl6 in T) /\ inhabited (let T := Hl6 in T)) -> Hl7.
Parameter xhl6 : Hl6.
Parameter xhl7 : Hl7.
Inductive Hc0 : Set := hc0a | hc0b.
Inductive Hc1 : Set :=
  hc1a | hc1b : (inhabited (Hc0 <: Set) /\ inhabited (Hc0 <: Set)) -> Hc1.
Inductive Hc2 : Set :=
  hc2a | hc2b : (inhabited (Hc1 <: Set) /\ inhabited (Hc1 <: Set)) -> Hc2.
Inductive Hc3 : Set :=
  hc3a | hc3b : (inhabited (Hc2 <: Set) /\ inhabited (Hc2 <: Set)) -> Hc3.
Inductive Hc4 : Set :=
  hc4a | hc4b : (inhabited (Hc3 <: Set) /\ inhabited (Hc3 <: Set)) -> Hc4.
Inductive Hc5 : Set :=
  hc5a | hc5b : (inhabited (Hc4 <: Set) /\ inhabited (Hc4 <: Set)) -> Hc5.
Inductive Hc6 : Set :=
  hc6a | hc6b : (inhabited (Hc5 <: Set) /\ inhabited (Hc5 <: Set)) -> Hc6.
Inductive Hc7 : Set :=
  hc7a | hc7b : (inhabited (Hc6 <: Set) /\ inhabited (Hc6 <: Set)) -> Hc7.
Parameter xhc6 : Hc6.
Parameter xhc7 : Hc7.

(* A cycle through the variable of a let, at the guard of the let and in the
   unfolding axiom of its definition. *)
Inductive Lt : Set := lt0 : Lt | lt1 : (let T := Lt in exists _ : T, True) -> Lt.
Parameter xlt : Lt.

(* A let whose value is a function, in a payload: the definition of the
   symbol of its lift is the lifting of the function under its name, whose
   equation holds the two guards at [Hd<k>], stated at each conversion of the
   let.  [Hd6] is within the budget and [Hd7] past it. *)
Inductive Hd0 : Set := hd0a | hd0b.
Inductive Hd1 : Set :=
  hd1a | hd1b : (let Q := fun b : bool => forall x y : Hd0, x = y in Q true) -> Hd1.
Inductive Hd2 : Set :=
  hd2a | hd2b : (let Q := fun b : bool => forall x y : Hd1, x = y in Q true) -> Hd2.
Inductive Hd3 : Set :=
  hd3a | hd3b : (let Q := fun b : bool => forall x y : Hd2, x = y in Q true) -> Hd3.
Inductive Hd4 : Set :=
  hd4a | hd4b : (let Q := fun b : bool => forall x y : Hd3, x = y in Q true) -> Hd4.
Inductive Hd5 : Set :=
  hd5a | hd5b : (let Q := fun b : bool => forall x y : Hd4, x = y in Q true) -> Hd5.
Inductive Hd6 : Set :=
  hd6a | hd6b : (let Q := fun b : bool => forall x y : Hd5, x = y in Q true) -> Hd6.
Inductive Hd7 : Set :=
  hd7a | hd7b : (let Q := fun b : bool => forall x y : Hd6, x = y in Q true) -> Hd7.
Parameter xhd6 : Hd6.
Parameter xhd7 : Hd7.

(* A let whose value is a type, under a family in term position: the
   membership bridge of [Wb T] mentions the symbol of the let, minted at each
   conversion, so it is built at each conversion, and it holds the expansion
   of the guard at [Wb T].  It is emitted, unless building it mints a lift,
   which drops it: at [Hw<k+1>] for [k > 0], the expansion of [Hw<k>] holds
   a let of its own.  [Hw5] is within the budget and [Hw6] past it. *)
Inductive Wb (A : Set) : Set := wb0 | wb1 : (exists _ : A, True) -> Wb A.
Inductive Hw0 : Set := hw0a | hw0b.
Inductive Hw1 : Set :=
  hw1a | hw1b : (let T := Hw0 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw1.
Inductive Hw2 : Set :=
  hw2a | hw2b : (let T := Hw1 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw2.
Inductive Hw3 : Set :=
  hw3a | hw3b : (let T := Hw2 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw3.
Inductive Hw4 : Set :=
  hw4a | hw4b : (let T := Hw3 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw4.
Inductive Hw5 : Set :=
  hw5a | hw5b : (let T := Hw4 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw5.
Inductive Hw6 : Set :=
  hw6a | hw6b : (let T := Hw5 in inhabited (Wb T) /\ inhabited (Wb T)) -> Hw6.
Parameter xhw5 : Hw5.
Parameter xhw6 : Hw6.

(* Nested lets, each value the sum of the previous variable with itself, in
   a payload: each let is lifted to one symbol applied to no variable. *)
Inductive Eb : Set :=
  eb0 | eb1 :
    (let a0 := 0 + 0 in let a1 := a0 + a0 in let a2 := a1 + a1 in
     let a3 := a2 + a2 in let a4 := a3 + a3 in let a5 := a4 + a4 in
     let a6 := a5 + a5 in let a7 := a6 + a6 in let a8 := a7 + a7 in
     let a9 := a8 + a8 in let a10 := a9 + a9 in let a11 := a10 + a10 in
     let a12 := a11 + a11 in let a13 := a12 + a12 in let a14 := a13 + a13 in
     let a15 := a14 + a14 in let a16 := a15 + a15 in let a17 := a16 + a16 in
     let a18 := a17 + a17 in let a19 := a18 + a18 in let a20 := a19 + a19 in
     let a21 := a20 + a20 in let a22 := a21 + a21 in let a23 := a22 + a22 in
     let a24 := a23 + a23 in let a25 := a24 + a24 in a25 = a25) -> Eb.
Parameter xeb : Eb.

(* Lifts that the translation shares, emitted once per problem: the types of
   [f] in [Hb8] and [Hb1] are lifted, and the unfolding axioms of the lifts
   hold the expansion of the guard at [Byte.byte], which the payload of
   [Hb2] holds itself.  The guards at [Hb8], [Hb2] and [Hb1] stay expanded,
   with their membership bridges and, for [Hb1], without. *)
Inductive Hb8 : Set :=
  hb8a | hb8b : (forall f : (forall b : bool, b = b -> Byte.byte), f = f) -> Hb8.
Inductive Hb2 : Set := hb2a | hb2b : (forall b : Byte.byte, b = b) -> Hb2.
Inductive Hb1 : Set := hb1a | hb1b : (forall f : bool -> Byte.byte, f = f) -> Hb1.
Parameter xhb8 : Hb8.
Parameter xhb2 : Hb2.
Parameter xhb1 : Hb1.

(* A chain through a let whose value is a function with a case on its
   argument, whose branch of [Some c] is a case on the argument [c] of the
   branch, whose leaf holds a proposition in term position with two guards
   at [Hn<k>]: the translation compiles the inner case in the lift of the
   function, [c] a variable of the lift.  [Hn5] is within the budget and
   [Hn6] past it. *)
Parameter ib : Prop -> bool.
Inductive Hn0 : Set := hn0a | hn0b.
Inductive Hn1 : Set :=
  hn1a | hn1b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn0, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn1.
Inductive Hn2 : Set :=
  hn2a | hn2b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn1, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn2.
Inductive Hn3 : Set :=
  hn3a | hn3b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn2, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn3.
Inductive Hn4 : Set :=
  hn4a | hn4b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn3, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn4.
Inductive Hn5 : Set :=
  hn5a | hn5b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn4, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn5.
Inductive Hn6 : Set :=
  hn6a | hn6b :
    (let f := fun o : option bool =>
       match o with
       | Some c =>
           match c with true => ib (forall x y : Hn5, x = y) | false => true end
       | None => true
       end in f (Some true) = true) -> Hn6.
Parameter xhn5 : Hn5.
Parameter xhn6 : Hn6.

(* A chain through a let whose value is a function with a case on a sum
   whose first parameter holds two guards at [Hp<k>]: the translation
   compiles the case in the lift of the let, minted at each conversion, and
   converts the parameters of the sum in the constructor pattern of each of
   its two equations, the first parameter a proposition in term position
   lifted at each conversion.  [Hp2] is within the budget and [Hp3] past
   it. *)
Inductive Hp0 : Set := hp0a | hp0b.
Inductive Hp1 : Set :=
  hp1a | hp1b :
    (let f := fun s : {forall x y : Hp0, x = y} + {True} =>
       match s with left _ => true | right _ => false end in
     f (right I) = true) -> Hp1.
Inductive Hp2 : Set :=
  hp2a | hp2b :
    (let f := fun s : {forall x y : Hp1, x = y} + {True} =>
       match s with left _ => true | right _ => false end in
     f (right I) = true) -> Hp2.
Inductive Hp3 : Set :=
  hp3a | hp3b :
    (let f := fun s : {forall x y : Hp2, x = y} + {True} =>
       match s with left _ => true | right _ => false end in
     f (right I) = true) -> Hp3.
Parameter xhp2 : Hp2.
Parameter xhp3 : Hp3.

(* A chain through functions closed over a variable whose type is the
   symbol of a let: the variable [x] of the function in the payload of
   [Hs<k+1>] has the type [T], whose symbol is minted at each conversion of
   the let and held by the key of the lift of the function, which is lifted
   at each conversion too, with the two guards at [Hs<k>].  [Hs3] is within
   the budget and [Hs4] past it. *)
Parameter qs : (bool -> Prop) -> Prop.
Inductive Hs0 : Set := hs0a | hs0b.
Inductive Hs1 : Set :=
  hs1a | hs1b :
    (let T := Hs0 in
     forall x : T, qs (fun b : bool => forall u v : Hs0, x = x)) ->
    Hs1.
Inductive Hs2 : Set :=
  hs2a | hs2b :
    (let T := Hs1 in
     forall x : T, qs (fun b : bool => forall u v : Hs1, x = x)) ->
    Hs2.
Inductive Hs3 : Set :=
  hs3a | hs3b :
    (let T := Hs2 in
     forall x : T, qs (fun b : bool => forall u v : Hs2, x = x)) ->
    Hs3.
Inductive Hs4 : Set :=
  hs4a | hs4b :
    (let T := Hs3 in
     forall x : T, qs (fun b : bool => forall u v : Hs3, x = x)) ->
    Hs4.
Parameter xhs3 : Hs3.
Parameter xhs4 : Hs4.

(* Index terms that nest instances of an indexed subset, in a function that
   the translation shares: the payload of [Hi<k>] holds the function
   [fun c => exists z : Ib t<k>, c = true], where [t<0>] is [True] and
   [t<j+1>] is [tib t<j>], [exists z : Ib t<j>, True].  The expansion of the
   guard at [Ib t<j+1>] converts its index three times, each a proposition
   in term position lifted at each conversion, with the guard at [Ib t<j>],
   so the lift of the function, emitted once, holds three times as many
   lifted propositions at each level.  [Hi3] is within the budget, its
   function holding 39 lifted propositions, and [Hi4] past it. *)
Parameter qi : (bool -> Prop) -> Prop.
Inductive Ib : Prop -> Type := ib0 : forall P : Prop, P = P -> Ib P.
Local Abbreviation tib t := (exists z : Ib t, True).
Inductive Hi1 : Set :=
  hi1a | hi1b :
    qi (fun c : bool => exists z : Ib (tib True), c = true) ->
    Hi1.
Inductive Hi2 : Set :=
  hi2a | hi2b :
    qi (fun c : bool => exists z : Ib (tib (tib True)), c = true) ->
    Hi2.
Inductive Hi3 : Set :=
  hi3a | hi3b :
    qi (fun c : bool => exists z : Ib (tib (tib (tib True))), c = true) ->
    Hi3.
Inductive Hi4 : Set :=
  hi4a | hi4b :
    qi (fun c : bool => exists z : Ib (tib (tib (tib (tib True)))), c = true) ->
    Hi4.
Parameter xhi3 : Hi3.
Parameter xhi4 : Hi4.

(* Ordinary types over [Byte.byte], each with a case or a function over it,
   all within the budget: a record whose proof field matches its byte, a
   subset of bytes whose predicate matches its subject, a subset of [nat]
   whose predicate matches the byte of its subject twice, and a subset of
   [bool] whose predicate applies two functions over bytes.  The cases of
   [vnat] and the functions of [vfun] are lifts that the translation shares,
   whose axioms together hold more symbols than the budget, and the
   expansion holds their occurrences alone. *)
Record Vrec : Set := {
  vrb : Byte.byte;
  vrp : match vrb with Byte.x00 => false | _ => true end = true }.
Definition vsel :=
  {b : Byte.byte | match b with Byte.x00 => 1 | Byte.x01 => 2 | _ => 0 end = 1}.
Definition vnat :=
  {n : nat |
   match Byte.of_nat n with Some Byte.x30 => true | _ => false end = true /\
   match Byte.of_nat n with Some Byte.x31 => true | _ => false end = true}.
Definition vfun :=
  {b : bool |
   (fun x : Byte.byte => match x with Byte.x00 => b | _ => negb b end)
     Byte.x01 = true /\
   (fun x : Byte.byte => match x with Byte.x01 => b | _ => negb b end)
     Byte.x00 = true}.
Parameter xvrec : Vrec.
Parameter xvsel : vsel.
Parameter xvnat : vnat.
Parameter xvfun : vfun.

(* A decider over lists of characters, an ordinary declaration: each tag of
   the guard at its [sumbool] converts the parameters, propositions in term
   position lifted at each conversion, and the function and the case within
   them are lifts that the translation shares.  The guard stays expanded. *)
Parameter vdec : forall l : list ascii,
  {List.Forall
     (fun c => match c with "a"%char | "e"%char => true | _ => false end
               = true) l} +
  {~ List.Forall
       (fun c => match c with "a"%char | "e"%char => true | _ => false end
                 = true) l}.

(* A chain through cases over a proof: the payload of [Q<k+1>] matches the
   erased proof of its premise, a case lifted under a key of its own at
   every conversion, whose branch has two guards at [Q<k>].  A declaration
   cannot match on a variable around itself, so this lift makes a chain and
   no cycle.  [Q3] is within the budget and [Q4] past it. *)
Inductive pw : Prop := pwc : pw.
Inductive Q0 : Set := q0a | q0b.
Inductive Q1 : Set :=
  q1a | q1b : (forall p : pw, match p with pwc => forall x y : Q0, x = y end) -> Q1.
Inductive Q2 : Set :=
  q2a | q2b : (forall p : pw, match p with pwc => forall x y : Q1, x = y end) -> Q2.
Inductive Q3 : Set :=
  q3a | q3b : (forall p : pw, match p with pwc => forall x y : Q2, x = y end) -> Q3.
Inductive Q4 : Set :=
  q4a | q4b : (forall p : pw, match p with pwc => forall x y : Q3, x = y end) -> Q4.
Parameter xq3 : Q3.
Parameter xq4 : Q4.

(* A payload the translation cannot read: that of [u1] holds primitive
   strings, so the guard at [U] is its typing atom, here inside the
   expansion of the guard at [T]. *)
Inductive U : Set := u0 : U | u1 : ("a"%pstring = "a"%pstring) -> U.
Inductive T : Set := t0 : T | t1 : (exists _ : U, True) -> T.
Parameter xt : T.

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
  idtac "guard_bounds: on Lp". Hammer_transl "Lp".
  idtac "guard_bounds: on lpx". Hammer_transl "lpx".
  idtac "guard_bounds: on lpc". Hammer_transl "lpc".
  idtac "guard_bounds: on lpm". Hammer_transl "lpm".
  idtac "guard_bounds: on y6". Hammer_transl "y6".
  idtac "guard_bounds: on y7". Hammer_transl "y7".
  idtac "guard_bounds: on xlet". Hammer_transl "xlet".
  idtac "guard_bounds: on xcast". Hammer_transl "xcast".
  idtac "guard_bounds: on xha4". Hammer_transl "xha4".
  idtac "guard_bounds: on xha5". Hammer_transl "xha5".
  idtac "guard_bounds: on xhl6". Hammer_transl "xhl6".
  idtac "guard_bounds: on xhl7". Hammer_transl "xhl7".
  idtac "guard_bounds: on xhc6". Hammer_transl "xhc6".
  idtac "guard_bounds: on xhc7". Hammer_transl "xhc7".
  idtac "guard_bounds: on xlt". Hammer_transl "xlt".
  idtac "guard_bounds: on xhd6". Hammer_transl "xhd6".
  idtac "guard_bounds: on xhd7". Hammer_transl "xhd7".
  idtac "guard_bounds: on xhw5". Hammer_transl "xhw5".
  idtac "guard_bounds: on xhw6". Hammer_transl "xhw6".
  idtac "guard_bounds: on xeb". Hammer_transl "xeb".
  idtac "guard_bounds: on xhb8". Hammer_transl "xhb8".
  idtac "guard_bounds: on xhb2". Hammer_transl "xhb2".
  idtac "guard_bounds: on xhb1". Hammer_transl "xhb1".
  idtac "guard_bounds: on xhn5". Hammer_transl "xhn5".
  idtac "guard_bounds: on xhn6". Hammer_transl "xhn6".
  idtac "guard_bounds: on xhp2". Hammer_transl "xhp2".
  idtac "guard_bounds: on xhp3". Hammer_transl "xhp3".
  idtac "guard_bounds: on xhs3". Hammer_transl "xhs3".
  idtac "guard_bounds: on xhs4". Hammer_transl "xhs4".
  idtac "guard_bounds: on xhi3". Hammer_transl "xhi3".
  idtac "guard_bounds: on xhi4". Hammer_transl "xhi4".
  idtac "guard_bounds: on xvrec". Hammer_transl "xvrec".
  idtac "guard_bounds: on xvsel". Hammer_transl "xvsel".
  idtac "guard_bounds: on xvnat". Hammer_transl "xvnat".
  idtac "guard_bounds: on xvfun". Hammer_transl "xvfun".
  idtac "guard_bounds: on vdec". Hammer_transl "vdec".
  idtac "guard_bounds: on xq3". Hammer_transl "xq3".
  idtac "guard_bounds: on xq4". Hammer_transl "xq4".
  idtac "guard_bounds: on xt". Hammer_transl "xt".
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
   conversion of [pj1] outlives the walk, and its literals keep names that
   no other literal and no bound variable of the part gets.  The expansion
   of the guard at [pR] is within the budget. *)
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

(* With no membership bridge: the cycle through the variable of a let, the
   guard at [Hb1], the cycle through the proof payload of [loopE], [E6]
   within the budget and [E7] past it, and [L], whose payload asks for no
   bridge and which is on no cycle. *)
Unset Hammer MembershipBridge.
Hammer_cleanup.
Goal True.
  idtac "guard_bounds: off xlt". Hammer_transl "xlt".
  idtac "guard_bounds: off xhb1". Hammer_transl "xhb1".
  idtac "guard_bounds: off loopE". Hammer_transl "loopE".
  idtac "guard_bounds: off le0". Hammer_transl "le0".
  idtac "guard_bounds: off lrolled". Hammer_transl "lrolled".
  idtac "guard_bounds: off lbase". Hammer_transl "lbase".
  idtac "guard_bounds: off x6". Hammer_transl "x6".
  idtac "guard_bounds: off x7". Hammer_transl "x7".
  idtac "guard_bounds: off xl". Hammer_transl "xl".
  exact I.
Qed.

(* The two families of one cycle, with no membership bridge, each part
   starting from a different family. *)
Hammer_cleanup.
Goal True.
  idtac "guard_bounds: ab-off ab". Hammer_transl "ab".
  idtac "guard_bounds: ab-off cycA". Hammer_transl "cycA".
  idtac "guard_bounds: ab-off cycB". Hammer_transl "cycB".
  idtac "guard_bounds: ab-off ca1". Hammer_transl "ca1".
  idtac "guard_bounds: ab-off isa0". Hammer_transl "isa0".
  idtac "guard_bounds: ab-off cb1". Hammer_transl "cb1".
  idtac "guard_bounds: ab-off isb0". Hammer_transl "isb0".
  exact I.
Qed.

Hammer_cleanup.
Goal True.
  idtac "guard_bounds: ba-off ba". Hammer_transl "ba".
  idtac "guard_bounds: ba-off cycB". Hammer_transl "cycB".
  idtac "guard_bounds: ba-off cycA". Hammer_transl "cycA".
  idtac "guard_bounds: ba-off cb1". Hammer_transl "cb1".
  idtac "guard_bounds: ba-off isb0". Hammer_transl "isb0".
  idtac "guard_bounds: ba-off ca1". Hammer_transl "ca1".
  idtac "guard_bounds: ba-off isa0". Hammer_transl "isa0".
  exact I.
Qed.
