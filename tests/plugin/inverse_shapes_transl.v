(* The generic inverses of families of each shape, printed by Hammer_transl:
   an enumeration (bool); Prop-sorted families with no parameter and no
   index, whose inverse is $True under the family (True, and tpred, whose
   constructor has fields); families with no constructor, which have no
   inverse (False, Empty_set, edata, epred); a Prop-sorted family at a
   proposition parameter (pbox); a family with a proof parameter and a
   payload (pparam) and one with a proof index (pindex), whose proofs are
   premises; a family whose arity ends in a definition (rsym); a data family
   with a proof index (dindex); a constructor with a payload before an
   informative field (pfirst); a mutual pair of families (evn, odn); a
   Prop-sorted family with parameters whose constructors have no field
   (pchoice); and a family whose index is typed by a let (K), last in each
   part, since its fresh identifiers shift those of what follows.  The
   declarations are printed by default, with Hammer InversionGuardOmission
   unset and with Hammer ClosureGuards set.  The Makefile redirects this
   file's output to inverse_shapes_transl.out; check-inverse-shapes-transl.sh
   compares it with inverse_shapes_transl.expected.  Hammer_transl keeps its
   caches across calls, so each flip of the options is followed by
   Hammer_cleanup. *)

From Hammer Require Import Hammer.

Inductive edata : Set := .
Inductive epred : nat -> Prop := .
Inductive tpred : Prop := tp : forall n : nat, n = n -> tpred.
Inductive pparam (n : nat) (h : 0 < n) : nat -> Type :=
| pp : forall m, m < n -> pparam n h (S m).
Inductive pindex : forall n : nat, n = n -> Prop :=
| pi : forall n, pindex n eq_refl.
Inductive pbox (P : Prop) : Prop := pb : P -> pbox P.
Definition rel (A : Type) := A -> A -> Prop.
Inductive rsym (A : Type) (R : rel A) : rel A :=
| rs_step : forall x y, R x y -> rsym A R x y
| rs_sym : forall x y, rsym A R x y -> rsym A R y x.
Inductive dindex : forall n : nat, n = n -> Type :=
| di : forall n, dindex n eq_refl.
Inductive pfirst : nat -> Type :=
| pf : forall n, 0 < n -> forall m : nat, pfirst (n + m).
Inductive evn : nat -> Type :=
| e0 : evn 0
| eS : forall n, odn n -> evn (S n)
with odn : nat -> Type :=
| oS : forall n, evn n -> odn (S n).
Inductive pchoice (A : Type) (x : A) : Prop := pc1 | pc2.
Inductive K : (let T := nat in T -> T) -> Type :=
| kc : forall n : nat, K (fun x => x + n).

Goal True.
  idtac "inverse_shapes: default bool". Hammer_transl "bool".
  idtac "inverse_shapes: default True". Hammer_transl "True".
  idtac "inverse_shapes: default tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: default False". Hammer_transl "False".
  idtac "inverse_shapes: default Empty_set". Hammer_transl "Empty_set".
  idtac "inverse_shapes: default edata". Hammer_transl "edata".
  idtac "inverse_shapes: default epred". Hammer_transl "epred".
  idtac "inverse_shapes: default pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: default pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: default pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: default rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: default dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: default pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: default evn". Hammer_transl "evn".
  idtac "inverse_shapes: default odn". Hammer_transl "odn".
  idtac "inverse_shapes: default pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: default K". Hammer_transl "K".
  exact I.
Qed.

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: guarded bool". Hammer_transl "bool".
  idtac "inverse_shapes: guarded True". Hammer_transl "True".
  idtac "inverse_shapes: guarded tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: guarded False". Hammer_transl "False".
  idtac "inverse_shapes: guarded Empty_set". Hammer_transl "Empty_set".
  idtac "inverse_shapes: guarded edata". Hammer_transl "edata".
  idtac "inverse_shapes: guarded epred". Hammer_transl "epred".
  idtac "inverse_shapes: guarded pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: guarded pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: guarded pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: guarded rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: guarded dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: guarded pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: guarded evn". Hammer_transl "evn".
  idtac "inverse_shapes: guarded odn". Hammer_transl "odn".
  idtac "inverse_shapes: guarded pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: guarded K". Hammer_transl "K".
  exact I.
Qed.
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: closure bool". Hammer_transl "bool".
  idtac "inverse_shapes: closure True". Hammer_transl "True".
  idtac "inverse_shapes: closure tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: closure False". Hammer_transl "False".
  idtac "inverse_shapes: closure Empty_set". Hammer_transl "Empty_set".
  idtac "inverse_shapes: closure edata". Hammer_transl "edata".
  idtac "inverse_shapes: closure epred". Hammer_transl "epred".
  idtac "inverse_shapes: closure pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: closure pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: closure pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: closure rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: closure dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: closure pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: closure evn". Hammer_transl "evn".
  idtac "inverse_shapes: closure odn". Hammer_transl "odn".
  idtac "inverse_shapes: closure pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: closure K". Hammer_transl "K".
  exact I.
Qed.
Unset Hammer ClosureGuards.
