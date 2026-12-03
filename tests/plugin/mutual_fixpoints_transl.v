(* Translation-shape harness for Hammer MutualFixpoints.  The Makefile
   redirects this file's output to mutual_fixpoints_transl.out and its dumps
   to a temporary directory; check-mutual-fixpoints-transl.sh asserts on both.

   A definition declared by [Fixpoint ... with ...] has its equations stated
   over its own constant and, for every other component of the block, over
   that component's constant: even(S(x)) = odd(x).  A problem holding one
   component also holds the bundles of all the others.  The bundle of each
   declaration is printed after a line "mutual_fixpoints: <part>
   <declaration>", which the checker splits the output at.  Hammer_transl
   and Hammer_dump_transl keep their caches across calls, so every flip of
   the option is followed by Hammer_cleanup, and so is every closure the
   checker compares byte for byte with another; hammer_replay_min cleans the
   translation itself. *)

From Hammer Require Import Hammer.
From Corelib Require Import PrimInt63 PrimFloat PrimString.

(* Two components over one inductive. *)
Fixpoint even (n : nat) : bool :=
  match n with O => true | S k => odd k end
with odd (n : nat) : bool :=
  match n with O => false | S k => even k end.

(* Three components: r0 calls r1 only, r1 calls r2 only, r2 calls r0 only. *)
Fixpoint r0 (n : nat) : nat :=
  match n with O => 0 | S k => r1 k end
with r1 (n : nat) : nat :=
  match n with O => 1 | S k => r2 k end
with r2 (n : nat) : nat :=
  match n with O => 2 | S k => r0 k end.

(* Components that inspect different inductives. *)
Inductive tree : Set :=
| node : nat -> forest -> tree
with forest : Set :=
| fnil : forest
| fcons : tree -> forest -> forest.

Fixpoint tsize (t : tree) : nat :=
  match t with node _ f => S (fsize f) end
with fsize (f : forest) : nat :=
  match f with fnil => 0 | fcons t f' => tsize t + fsize f' end.

(* A block under a section variable: fun c => fix ... *)
Section Par.
  Variable c : nat.
  Fixpoint pe (n : nat) : nat :=
    match n with O => c | S k => po k end
  with po (n : nat) : nat :=
    match n with O => S c | S k => pe k end.
End Par.

(* A block inside a module. *)
Module M.
  Fixpoint me (n : nat) : bool :=
    match n with O => true | S k => mo k end
  with mo (n : nat) : bool :=
    match n with O => false | S k => me k end.
End M.

(* Parameters bound inside the block. *)
Fixpoint le (A : Type) (l : list A) : bool :=
  match l with nil => true | cons _ t => lo A t end
with lo (A : Type) (l : list A) : bool :=
  match l with nil => false | cons _ t => le A t end.

(* No sibling constant: the block is written inside one definition. *)
Definition man : nat -> bool :=
  fix a (n : nat) : bool := match n with O => true | S k => b k end
  with b (n : nat) : bool := match n with O => false | S k => a k end
  for a.

(* A binder named like a constant of the module whose value is another
   block: odd above. *)
Definition col : nat -> nat :=
  fix cola (n : nat) : nat := match n with O => 0 | S k => odd k end
  with odd (n : nat) : nat := match n with O => 1 | S k => cola k end
  for cola.

(* Blocks that differ from the block of the binder's namesake only at
   primitive integers, at primitive floats and at primitive projections, which
   the translation does not represent: pcol, fcol and jcol keep the fresh
   symbol.  A primitive projection reaches the translation as its
   compatibility constant applied to the record. *)
Definition pcol : nat -> int :=
  fix ev (n : nat) : int := match n with O => 1%uint63 | S m => od m end
  with od (n : nat) : int := match n with O => 2%uint63 | S m => ev m end
  for ev.
Definition od : nat -> int :=
  fix ev (n : nat) : int := match n with O => 3%uint63 | S m => od m end
  with od (n : nat) : int := match n with O => 4%uint63 | S m => ev m end
  for od.

Definition fcol : nat -> float :=
  fix fe (n : nat) : float := match n with O => 1.5%float | S m => fo m end
  with fo (n : nat) : float := match n with O => 2.5%float | S m => fe m end
  for fe.
Definition fo : nat -> float :=
  fix fe (n : nat) : float := match n with O => 3.5%float | S m => fo m end
  with fo (n : nat) : float := match n with O => 4.5%float | S m => fe m end
  for fo.

#[projections(primitive)] Record pr : Set := mkpr { pa : nat; pb : nat }.
Definition jcol : pr -> nat -> nat :=
  fix je (r : pr) (n : nat) : nat := match n with O => r.(pa) | S m => jo r m end
  with jo (r : pr) (n : nat) : nat := match n with O => 0 | S m => je r m end
  for je.
Definition jo : pr -> nat -> nat :=
  fix je (r : pr) (n : nat) : nat := match n with O => r.(pb) | S m => jo r m end
  with jo (r : pr) (n : nat) : nat := match n with O => 0 | S m => je r m end
  for jo.

(* A block declared by Fixpoint ... with ... holding primitive integers. *)
Fixpoint ie (n : nat) : int := match n with O => 1%uint63 | S k => io k end
with io (n : nat) : int := match n with O => 2%uint63 | S k => ie k end.

(* The value of sod is the block of sev at sod, but its type, convertible to
   nat -> nat, holds a primitive string, which the translation cannot
   encode: sev keeps the fresh symbol. *)
Definition sev : nat -> nat :=
  fix sev (n : nat) : nat := match n with O => 0 | S m => sod m end
  with sod (n : nat) : nat := match n with O => 1 | S m => sev m end
  for sev.
Definition sod : (fun _ : string => nat -> nat) "a"%pstring :=
  fix sev (n : nat) : nat := match n with O => 0 | S m => sod m end
  with sod (n : nat) : nat := match n with O => 1 | S m => sev m end
  for sod.

(* A block of cofixpoints, whose components are named like those of a block
   of fixpoints. *)
CoInductive stream : Set := scons : nat -> stream -> stream.

CoFixpoint zs : stream := scons 0 os
with os : stream := scons 1 zs.

(* A block with a component whose type is a proposition: gz is not named,
   and is a fresh symbol in the bundle of fz whatever the switch. *)
Fixpoint fz (n : nat) : nat :=
  match n with O => 0 | S k => match gz k with I => S (fz k) end end
with gz (n : nat) : True :=
  match n with O => I | S k => match fz k with O => I | S _ => gz k end end.

(* Blocks translated with the switch unset alone, for the decision log:
   the lines of oe and oman are those of even and man. *)
Fixpoint oe (n : nat) : bool :=
  match n with O => true | S k => oo k end
with oo (n : nat) : bool :=
  match n with O => false | S k => oe k end.

Definition oman : nat -> bool :=
  fix a (n : nat) : bool := match n with O => true | S k => b k end
  with b (n : nat) : bool := match n with O => false | S k => a k end
  for a.

(* A block that the statement of minimized_par does not mention: par is
   defined by its component od3. *)
Fixpoint ev3 (n : nat) : bool :=
  match n with O => true | S k => od3 k end
with od3 (n : nat) : bool :=
  match n with O => false | S k => ev3 k end.

Definition par (n : nat) : bool := od3 n.

Goal True.
  idtac "mutual_fixpoints: on even". Hammer_transl "even".
  idtac "mutual_fixpoints: on odd". Hammer_transl "odd".
  idtac "mutual_fixpoints: on r0". Hammer_transl "r0".
  idtac "mutual_fixpoints: on r1". Hammer_transl "r1".
  idtac "mutual_fixpoints: on r2". Hammer_transl "r2".
  idtac "mutual_fixpoints: on tsize". Hammer_transl "tsize".
  idtac "mutual_fixpoints: on fsize". Hammer_transl "fsize".
  idtac "mutual_fixpoints: on pe". Hammer_transl "pe".
  idtac "mutual_fixpoints: on po". Hammer_transl "po".
  idtac "mutual_fixpoints: on M.me". Hammer_transl "M.me".
  idtac "mutual_fixpoints: on M.mo". Hammer_transl "M.mo".
  idtac "mutual_fixpoints: on le". Hammer_transl "le".
  idtac "mutual_fixpoints: on lo". Hammer_transl "lo".
  idtac "mutual_fixpoints: on man". Hammer_transl "man".
  idtac "mutual_fixpoints: on col". Hammer_transl "col".
  idtac "mutual_fixpoints: on pcol". Hammer_transl "pcol".
  idtac "mutual_fixpoints: on fcol". Hammer_transl "fcol".
  idtac "mutual_fixpoints: on jcol". Hammer_transl "jcol".
  idtac "mutual_fixpoints: on ie". Hammer_transl "ie".
  idtac "mutual_fixpoints: on io". Hammer_transl "io".
  idtac "mutual_fixpoints: on sev". Hammer_transl "sev".
  idtac "mutual_fixpoints: on zs". Hammer_transl "zs".
  idtac "mutual_fixpoints: on os". Hammer_transl "os".
  idtac "mutual_fixpoints: on fz". Hammer_transl "fz".
  idtac "mutual_fixpoints: on gz". Hammer_transl "gz".
  exact I.
Qed.

Hammer_dump_transl "even" "on-even.p".
Hammer_dump_transl "r0" "on-r0.p".
Hammer_dump_transl "tsize" "on-tsize.p".
Hammer_dump_transl "zs" "on-zs.p".

(* The closures compared byte for byte with those of the switch unset, each
   dumped after Hammer_cleanup. *)
Hammer_cleanup. Hammer_dump_transl "Nat.add" "on-add.p".
Hammer_cleanup. Hammer_dump_transl "man" "on-man.p".
Hammer_cleanup. Hammer_dump_transl "col" "on-col.p".
Hammer_cleanup. Hammer_dump_transl "pcol" "on-pcol.p".
Hammer_cleanup. Hammer_dump_transl "fcol" "on-fcol.p".
Hammer_cleanup. Hammer_dump_transl "jcol" "on-jcol.p".
Hammer_cleanup. Hammer_dump_transl "sev" "on-sev.p".
Hammer_cleanup. Hammer_dump_transl "fz" "on-fz.p".

Unset Hammer MutualFixpoints.
Hammer_cleanup.
Goal True.
  idtac "mutual_fixpoints: off even". Hammer_transl "even".
  idtac "mutual_fixpoints: off odd". Hammer_transl "odd".
  idtac "mutual_fixpoints: off man". Hammer_transl "man".
  idtac "mutual_fixpoints: off col". Hammer_transl "col".
  idtac "mutual_fixpoints: off pcol". Hammer_transl "pcol".
  idtac "mutual_fixpoints: off fcol". Hammer_transl "fcol".
  idtac "mutual_fixpoints: off jcol". Hammer_transl "jcol".
  idtac "mutual_fixpoints: off sev". Hammer_transl "sev".
  idtac "mutual_fixpoints: off zs". Hammer_transl "zs".
  idtac "mutual_fixpoints: off fz". Hammer_transl "fz".
  idtac "mutual_fixpoints: off gz". Hammer_transl "gz".
  idtac "mutual_fixpoints: off oe". Hammer_transl "oe".
  idtac "mutual_fixpoints: off oman". Hammer_transl "oman".
  exact I.
Qed.

Hammer_dump_transl "even" "off-even.p".
Hammer_cleanup. Hammer_dump_transl "Nat.add" "off-add.p".
Hammer_cleanup. Hammer_dump_transl "man" "off-man.p".
Hammer_cleanup. Hammer_dump_transl "col" "off-col.p".
Hammer_cleanup. Hammer_dump_transl "pcol" "off-pcol.p".
Hammer_cleanup. Hammer_dump_transl "fcol" "off-fcol.p".
Hammer_cleanup. Hammer_dump_transl "jcol" "off-jcol.p".
Hammer_cleanup. Hammer_dump_transl "sev" "off-sev.p".
Hammer_cleanup. Hammer_dump_transl "fz" "off-fz.p".

Set Hammer MutualFixpoints.
Hammer_cleanup.
Goal True.
  idtac "mutual_fixpoints: again even". Hammer_transl "even".
  exact I.
Qed.

(* The core cites the equation of odd alone, and odd is selected for it
   alone: the problem hammer_replay_min writes holds the bundle of even
   too. *)
Lemma minimized_odd : odd 1 = true.
Proof.
  hammer_replay_min "cvc4" "cores/mutual-odd.out" "min-odd.p".
  reflexivity.
Qed.

Unset Hammer MutualFixpoints.
Lemma minimized_odd_off : odd 1 = true.
Proof.
  hammer_replay_min "cvc4" "cores/mutual-odd.out" "min-odd-off.p".
  reflexivity.
Qed.
Set Hammer MutualFixpoints.

(* The core cites the definitions of par and of od3, which only the
   definition of par mentions. *)
Lemma minimized_par : par 1 = true.
Proof.
  hammer_replay_min "cvc4" "cores/mutual-par.out" "min-par.p".
  reflexivity.
Qed.
