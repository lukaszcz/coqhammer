(* Translation-shape harness for Hammer IndexTerms.  The Makefile redirects
   this file's output to index_terms_transl.out; check-index-terms-transl.sh
   asserts on it.

   The result indices of a constructor are read with their constructor heads
   exposed and their stuck terms as the declaration wrote them: the inversion
   axiom of [stepv] states [i = mul(n,m) & j = S(add(n,m))], over the named
   functions, while the typing of the constructor keeps its declared type.
   The bundle of each declaration is printed after a line "index_terms:
   <part> <declaration>", which the checker splits the output at.  The part
   "on" is translated with the switches at their defaults, "nomutual" with
   Hammer MutualFixpoints unset, "off" with Hammer IndexTerms unset,
   "unsimplified-off" with Hammer InversionSimplification unset as well,
   "unsimplified" with Hammer InversionSimplification alone unset, and
   "again" with both set again in the same process.  Hammer_transl keeps its
   caches across calls, so every flip of an option is followed by
   Hammer_cleanup. *)

From Hammer Require Import Hammer.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

(* A stuck recursive function as the whole index. *)
Inductive app2 : nat -> Set := mk2 : forall n m : nat, app2 (n + m).
(* A constructor head exposed by one unfolding, the recursive call refolded. *)
Inductive app3 : nat -> Set := mk3 : forall n m : nat, app3 (S n + m).
(* Two unfoldings down to a field. *)
Inductive fam_2 : nat -> Set := mk2n : forall n : nat, fam_2 (2 + n).
(* A written constructor head over a stuck argument. *)
Inductive fam_s : nat -> Set := mks : forall n m : nat, fam_s (S (n * m)).
(* A family with a parameter and a field over the index function. *)
Inductive joined (A : Type) : nat -> Type :=
| join : forall n m, vec A (n + m) -> joined A (m + n).
(* A predicate: the constructor statement against the inverse. *)
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).

(* An index that reduces to a field: the family is still forded. *)
Inductive fam_id : nat -> Set := mkid : forall n : nat, fam_id (id n).
(* A stuck definition that is not recursive, kept by its name. *)
Definition double (n : nat) := n + n.
Inductive fam_d : nat -> Set := mkd : forall n : nat, fam_d (double n).
(* A function [fun A => fix ...], refolded with its parameter. *)
Inductive fam_l : nat -> Set :=
| mkl : forall (x : nat) (l : list nat), fam_l (length (x :: l)).

(* A block declared by Fixpoint ... with ...: the reduction passes through
   the other component, which is named by its constant with Hammer
   MutualFixpoints set. *)
Fixpoint f1 (n : nat) : nat := match n with 0 => 0 | S k => S (f2 k) end
with f2 (n : nat) : nat := match n with 0 => 0 | S k => f1 k end.
Inductive fam_m : nat -> Set := mkm : forall n : nat, fam_m (f1 (S n)).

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
Inductive fam_t : nat -> Set := mkt : forall k f, fam_t (tsize (node k f)).

(* Every step emits a constructor, through two different siblings. *)
Fixpoint c0 (n : nat) : nat :=
  match n with O => 0 | S k => S (c1 k) end
with c1 (n : nat) : nat :=
  match n with O => 0 | S k => S (c2 k) end
with c2 (n : nat) : nat :=
  match n with O => 0 | S k => S (c0 k) end.
Inductive fam_c : nat -> Set := mkc : forall n, fam_c (c0 (S (S n))).

(* A sibling and back, under a section variable. *)
Section Par.
  Variable c : nat.
  Fixpoint qe (n : nat) : nat :=
    match n with O => c | S k => S (qo k) end
  with qo (n : nat) : nat :=
    match n with O => c | S k => S (qe k) end.
End Par.
Inductive fam_q : nat -> Set := mkq : forall c n, fam_q (qe c (S (S n))).

(* The fallbacks, where the index is read as written: a block written inside
   one definition, whose other component has no constant; a fixpoint hidden
   inside another definition; and 512 successors, past the exposure limit. *)
Definition cman : nat -> nat :=
  fix a (n : nat) : nat := match n with O => 0 | S k => S (b k) end
  with b (n : nat) : nat := match n with O => 0 | S k => S (a k) end
  for a.
Inductive fam_cm : nat -> Set := mkcm : forall n, fam_cm (cman (S (S n))).
Definition hid (n : nat) : nat :=
  S ((fix g (k : nat) : nat := match k with 0 => 0 | S k' => g k' end) n).
Inductive fam_h : nat -> Set := mkh : forall n : nat, fam_h (hid n).
Inductive fam_p : nat -> Set := mkp : fam_p (Nat.pow 2 9).

(* A library family, Desc of Stdlib.Relations.Relation_Operators, whose
   index (l ++ [y]) ++ [x] is a stuck call over a stuck call, is printed
   too. *)

(* Positions that are not exposed: an index that is a type, and one that is
   a proof. *)
Inductive fam_ty : Type -> Type := mkty : forall A : Type, A -> fam_ty (id A).
Inductive fam_pr : forall n : nat, n = n -> Set :=
| mkpr : forall n : nat, fam_pr (id n) (id (@eq_refl nat n)).

(* A constructor-valued index whose constructor's own result holds a large
   closed computation.  The type index of [fam_w] repeats that result, so
   the bounds of [fam_w] stress the reading of the family's own indices as
   much as the inspection of [wr].  [fam_w2] has the computation only in the
   declared result of [wr], behind the definition [W].  Its bounds hold for
   the reading of [wr]'s telescope as declared, but do not show that the
   reader avoids evaluating that result: the evaluation of 10^5 successors
   costs a fraction of a second, far within the bound. *)
Inductive wrap : nat -> Set := wr : nat -> wrap (Nat.pow 10 5).
Inductive fam_w : forall T : Set, T -> Set :=
| mkw : forall x, fam_w (wrap (Nat.pow 10 5)) (wr x).
Definition W := wrap (Nat.pow 10 5).
Inductive fam_w2 : W -> Set := mkw2 : forall x, fam_w2 (wr x).

(* Lets and casts, conversions the exposure contracts: a let and a cast that
   an unfolding produces, and a cast written in the index. *)
Definition sl (n : nat) := S (let y := n in y + y).
Inductive fam_sl : nat -> Set := mksl : forall n, fam_sl (sl n).
Definition sc (n : nat) := S ((n : nat) + n).
Inductive fam_sc : nat -> Set := mksc : forall n, fam_sc (sc n).
Inductive fam_ci : nat -> Set := mkci : forall n, fam_ci ((S n : nat) + 0).
(* A let whose zeta-reduction exceeds the node limit, written in the index
   and produced by an unfolding: each index is read as written. *)
Inductive fam_lw : nat -> Set :=
| mklw : forall n,
    fam_lw (let a := n * n in let b := a + a in let c := b + b in
            let d := c + c in let e := d + d in let f := e + e in f + f).
Definition lets (n : nat) :=
  S (let a := n * n in let b := a + a in let c := b + b in
     let d := c + c in let e := d + d in let f := e + e in f + f).
Inductive fam_lu : nat -> Set := mklu : forall n, fam_lu (lets n).
(* Lifted forms: an abstraction that an unfolding produces, read as written,
   and a match the index writes, which the exposure keeps under [S]. *)
Inductive tfun : Set := cf : (nat -> nat) -> tfun.
Definition wrapf (n : nat) := cf (fun x => x + n).
Inductive fam_f : tfun -> Set := mkf : forall n, fam_f (wrapf n).
Definition sw (x : nat) := S x.
Inductive fam_am : nat -> Set :=
| mkam : forall n, fam_am (sw (match n with 0 => 0 | S k => k end)).
(* A stuck sum over an opaque constant: [0 + opq n] does not reduce at its
   head, and it is read as written. *)
Definition opq (n : nat) : nat. exact (S n). Qed.
Inductive fam_o : nat -> Set := mko : forall n, fam_o (0 + opq n).

Goal True.
  idtac "index_terms: on app2". Hammer_transl "app2".
  idtac "index_terms: on mk2". Hammer_transl "mk2".
  idtac "index_terms: on app3". Hammer_transl "app3".
  idtac "index_terms: on mk3". Hammer_transl "mk3".
  idtac "index_terms: on fam_2". Hammer_transl "fam_2".
  idtac "index_terms: on mk2n". Hammer_transl "mk2n".
  idtac "index_terms: on fam_s". Hammer_transl "fam_s".
  idtac "index_terms: on mks". Hammer_transl "mks".
  idtac "index_terms: on joined". Hammer_transl "joined".
  idtac "index_terms: on join". Hammer_transl "join".
  idtac "index_terms: on stepv". Hammer_transl "stepv".
  idtac "index_terms: on st". Hammer_transl "st".
  idtac "index_terms: on fam_id". Hammer_transl "fam_id".
  idtac "index_terms: on mkid". Hammer_transl "mkid".
  idtac "index_terms: on fam_d". Hammer_transl "fam_d".
  idtac "index_terms: on mkd". Hammer_transl "mkd".
  idtac "index_terms: on fam_l". Hammer_transl "fam_l".
  idtac "index_terms: on mkl". Hammer_transl "mkl".
  idtac "index_terms: on fam_m". Hammer_transl "fam_m".
  idtac "index_terms: on fam_t". Hammer_transl "fam_t".
  idtac "index_terms: on fam_c". Hammer_transl "fam_c".
  idtac "index_terms: on fam_q". Hammer_transl "fam_q".
  idtac "index_terms: on fam_cm". Hammer_transl "fam_cm".
  idtac "index_terms: on fam_h". Hammer_transl "fam_h".
  idtac "index_terms: on fam_p". Hammer_transl "fam_p".
  idtac "index_terms: on mkp". Hammer_transl "mkp".
  idtac "index_terms: on fam_ty". Hammer_transl "fam_ty".
  idtac "index_terms: on fam_pr". Hammer_transl "fam_pr".
  idtac "index_terms: on Desc".
  Hammer_transl "Stdlib.Relations.Relation_Operators.Desc".
  idtac "index_terms: on fam_w". Time Hammer_transl "fam_w".
  idtac "index_terms: on mkw". Time Hammer_transl "mkw".
  idtac "index_terms: on fam_w2". Time Hammer_transl "fam_w2".
  idtac "index_terms: on mkw2". Time Hammer_transl "mkw2".
  idtac "index_terms: on fam_sl". Hammer_transl "fam_sl".
  idtac "index_terms: on fam_sc". Hammer_transl "fam_sc".
  idtac "index_terms: on fam_ci". Hammer_transl "fam_ci".
  idtac "index_terms: on fam_lw". Hammer_transl "fam_lw".
  idtac "index_terms: on fam_lu". Hammer_transl "fam_lu".
  idtac "index_terms: on fam_f". Hammer_transl "fam_f".
  idtac "index_terms: on fam_am". Hammer_transl "fam_am".
  idtac "index_terms: on fam_o". Hammer_transl "fam_o".
  exact I.
Qed.

Unset Hammer MutualFixpoints.
Hammer_cleanup.
Goal True.
  idtac "index_terms: nomutual fam_m". Hammer_transl "fam_m".
  idtac "index_terms: nomutual fam_t". Hammer_transl "fam_t".
  idtac "index_terms: nomutual fam_c". Hammer_transl "fam_c".
  idtac "index_terms: nomutual fam_q". Hammer_transl "fam_q".
  exact I.
Qed.
Set Hammer MutualFixpoints.

Unset Hammer IndexTerms.
Hammer_cleanup.
Goal True.
  idtac "index_terms: off app3". Hammer_transl "app3".
  idtac "index_terms: off stepv". Hammer_transl "stepv".
  idtac "index_terms: off fam_ty". Hammer_transl "fam_ty".
  idtac "index_terms: off fam_m". Hammer_transl "fam_m".
  idtac "index_terms: off fam_ci". Hammer_transl "fam_ci".
  idtac "index_terms: off fam_o". Hammer_transl "fam_o".
  idtac "index_terms: off Desc".
  Hammer_transl "Stdlib.Relations.Relation_Operators.Desc".
  exact I.
Qed.

Unset Hammer InversionSimplification.
Hammer_cleanup.
Goal True.
  idtac "index_terms: unsimplified-off fam_ty". Hammer_transl "fam_ty".
  exact I.
Qed.

Set Hammer IndexTerms.
Hammer_cleanup.
Goal True.
  idtac "index_terms: unsimplified fam_id". Hammer_transl "fam_id".
  idtac "index_terms: unsimplified fam_pr". Hammer_transl "fam_pr".
  exact I.
Qed.

Set Hammer InversionSimplification.
Hammer_cleanup.
Goal True.
  idtac "index_terms: again app3". Hammer_transl "app3".
  idtac "index_terms: again stepv". Hammer_transl "stepv".
  idtac "index_terms: again fam_ty". Hammer_transl "fam_ty".
  idtac "index_terms: again fam_m". Hammer_transl "fam_m".
  idtac "index_terms: end".
  exact I.
Qed.
