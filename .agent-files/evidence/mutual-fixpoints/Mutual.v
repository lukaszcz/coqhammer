(* Mutual fixpoint blocks: how each component's definition is translated.
   See README.md for how to run this with and without the prototype. *)
From Hammer Require Import Hammer.

(* two components over one inductive *)
Fixpoint even (n : nat) : bool :=
  match n with O => true | S k => odd k end
with odd (n : nat) : bool :=
  match n with O => false | S k => even k end.

(* three components; r0 calls r1 only, r1 calls r2 only, r2 calls r0 only *)
Fixpoint r0 (n : nat) : nat :=
  match n with O => 0 | S k => r1 k end
with r1 (n : nat) : nat :=
  match n with O => 1 | S k => r2 k end
with r2 (n : nat) : nat :=
  match n with O => 2 | S k => r0 k end.

(* components that inspect different inductives *)
Inductive tree : Set :=
| node : nat -> forest -> tree
with forest : Set :=
| fnil : forest
| fcons : tree -> forest -> forest.

Fixpoint tsize (t : tree) : nat :=
  match t with node _ f => S (fsize f) end
with fsize (f : forest) : nat :=
  match f with fnil => 0 | fcons t f' => tsize t + fsize f' end.

(* a block under section variables: fun c => fix ... *)
Section Par.
  Variable c : nat.
  Fixpoint pe (n : nat) : nat :=
    match n with O => c | S k => po k end
  with po (n : nat) : nat :=
    match n with O => S c | S k => pe k end.
End Par.

(* a block inside a module *)
Module M.
  Fixpoint me (n : nat) : bool :=
    match n with O => true | S k => mo k end
  with mo (n : nat) : bool :=
    match n with O => false | S k => me k end.
End M.

(* parameters bound inside the block *)
Fixpoint le (A : Type) (l : list A) : bool :=
  match l with nil => true | cons _ t => lo A t end
with lo (A : Type) (l : list A) : bool :=
  match l with nil => false | cons _ t => le A t end.

(* no sibling constant: the block is written inside one definition *)
Definition man : nat -> bool :=
  fix a (n : nat) : bool := match n with O => true | S k => b k end
  with b (n : nat) : bool := match n with O => false | S k => a k end
  for a.

(* a binder named like an unrelated constant of the module: [odd] exists above,
   with a different block *)
Definition col : nat -> nat :=
  fix cola (n : nat) : nat := match n with O => 0 | S k => odd k end
  with odd (n : nat) : nat := match n with O => 1 | S k => cola k end
  for cola.

(* every step emits a constructor, so reduction passes through the siblings *)
Fixpoint c0 (n : nat) : nat :=
  match n with O => 0 | S k => S (c1 k) end
with c1 (n : nat) : nat :=
  match n with O => 0 | S k => S (c2 k) end
with c2 (n : nat) : nat :=
  match n with O => 0 | S k => S (c0 k) end.

Section Par2.
  Variable c : nat.
  Fixpoint qe (n : nat) : nat :=
    match n with O => c | S k => S (qo k) end
  with qo (n : nat) : nat :=
    match n with O => c | S k => S (qe k) end.
End Par2.

(* families whose result index is computed by a mutual component: what the
   index-term reader of PLAN.md 3.1 returns for them *)
Inductive fam_c : nat -> Set := mkc : forall n, fam_c (c0 (S (S n))).
Inductive fam_q : nat -> Set := mkq : forall c n, fam_q (qe c (S (S n))).
Inductive fam_e : bool -> Set := mke : forall n, fam_e (even (S n)).
Inductive fam_r : nat -> Set := mkr : forall n, fam_r (r0 (S (S n))).
Inductive fam_pe : nat -> Set := mkpe : forall c n, fam_pe (pe c (S n)).
Inductive fam_t : nat -> Set := mkt : forall k f, fam_t (tsize (node k f)).
Inductive fam_man : bool -> Set := mkman : forall n, fam_man (man (S n)).

Hammer_transl "even".
Hammer_transl "odd".
Hammer_transl "r0".
Hammer_transl "r1".
Hammer_transl "r2".
Hammer_transl "tsize".
Hammer_transl "fsize".
Hammer_transl "pe".
Hammer_transl "po".
Hammer_transl "M.me".
Hammer_transl "le".
Hammer_transl "man".
Hammer_transl "col".
Hammer_transl "Nat.add".

Hammer_transl "fam_c".
Hammer_transl "mkc".
Hammer_transl "fam_q".
Hammer_transl "mkq".
Hammer_transl "fam_e".
Hammer_transl "mke".
Hammer_transl "fam_r".
Hammer_transl "mkr".
Hammer_transl "fam_pe".
Hammer_transl "mkpe".
Hammer_transl "fam_t".
Hammer_transl "mkt".
Hammer_transl "fam_man".
Hammer_transl "mkman".

(* what is delivered when one component alone is selected *)
Hammer_dump_transl "even" "closure-even.p".
Hammer_dump_transl "r0" "closure-r0.p".
Hammer_dump_transl "tsize" "closure-tsize.p".
