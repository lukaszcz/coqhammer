(* A proof in a slot typed by a parameter of a data family.  The Makefile
   sends the dumps of this file to a temporary directory and
   check-prop-param-transl.sh asserts on them.

   The translation writes such a proof in two ways: a closed proof is erased
   from the constructor term (vcons with three arguments, the payload left
   out), and a proof named by a hypothesis is kept (vcons with four).  The
   inversion axiom of vec, which without its outer typing guards also applies
   at a proposition parameter, has the same consequent with and without the
   guards. *)

From Hammer Require Import Hammer.
Set Hammer Predictions 16.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

(* A closed proof in the slot typed by the parameter. *)
Lemma closed_proof (a : nat) (w : vec (a = a) 1) :
  w = vcons (a = a) 0 eq_refl (vnil (a = a)) -> w = w.
Proof.
  intro H.
  hammer_dump "pp-closed.p".
  Unset Hammer InversionGuardOmission.
  hammer_dump "pp-closed-guarded.p".
  Set Hammer InversionGuardOmission.
Abort.

(* A proof named by a hypothesis in the same slot. *)
Lemma hyp_proof (P : Prop) (n : nat) (w : vec P n) (p : P) :
  vcons P n p w = vcons P n p w.
Proof. hammer_dump "pp-hyp.p". Abort.

(* The same family at a data instance. *)
Lemma data (a : nat) (w : vec nat 1) : w = vcons nat 0 a (vnil nat) -> w = w.
Proof. intro H. hammer_dump "pp-data.p". Abort.

(* A library container at a proposition. *)
Lemma list_closed (a : nat) (l : list (a = a)) : l = cons eq_refl nil -> l = l.
Proof. intro H. hammer_dump "pp-list.p". Abort.
