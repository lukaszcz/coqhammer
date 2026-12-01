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
   (pchoice); the families whose bare fields Hammer InversionSimplification
   solves or leaves: a field that is the index (packet), a field at two
   positions (rep), a dependent field at the second index beside a stuck
   first one (J), a field whose type is a fixpoint at the solved field
   (cfam), stuck indices (stepv), constructor indices (ev, vec, fin); the
   families with a field or a payload typed by a let whose body is the
   family, which the translation turns into its atom (lt2, evl); and a
   family whose index is typed by a let (K), last in each part, since its
   fresh identifiers shift those of what follows.  The declarations are
   printed by default, with Hammer InversionGuardOmission unset and with
   Hammer ClosureGuards set, then in the same three settings with Hammer
   InversionSimplification unset, and by default once more, after the
   switch is set back.  The Makefile redirects this file's output to
   inverse_shapes_transl.out; check-inverse-shapes-transl.sh compares it
   with inverse_shapes_transl.expected and asserts on it.  Hammer_transl
   keeps its caches across calls, so each flip of the options is followed by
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
Parameter P : nat -> Prop.
Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> P n -> packet n.
Inductive rep : nat -> nat -> Prop := rp : forall n, rep n n.
Parameter jf : nat -> nat.
Parameter JB : nat -> Type.
Parameter JR : forall i, JB i -> Prop.
Inductive J : forall i, JB i -> Prop :=
| mkJ : forall n (x : JB (jf n)), JR (jf n) x -> J (jf n) x.
Fixpoint T (n : nat) : Type := match n with 0 => unit | S _ => bool end.
Inductive cfam : nat -> Type := cfc : forall n, T n -> cfam n.
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).
Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).
Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).
Inductive fin : nat -> Set :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).
Inductive lt2 : nat -> Type :=
| l0 : lt2 0
| l1 : forall n, (let k := n in lt2 k) -> lt2 (S n).
Inductive evl : nat -> Prop :=
| evl0 : evl 0
| evlS : forall n, (let k := n in evl k) -> evl (S (S n)).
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
  idtac "inverse_shapes: default packet". Hammer_transl "packet".
  idtac "inverse_shapes: default rep". Hammer_transl "rep".
  idtac "inverse_shapes: default J". Hammer_transl "J".
  idtac "inverse_shapes: default cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: default stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: default ev". Hammer_transl "ev".
  idtac "inverse_shapes: default vec". Hammer_transl "vec".
  idtac "inverse_shapes: default fin". Hammer_transl "fin".
  idtac "inverse_shapes: default lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: default evl". Hammer_transl "evl".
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
  idtac "inverse_shapes: guarded packet". Hammer_transl "packet".
  idtac "inverse_shapes: guarded rep". Hammer_transl "rep".
  idtac "inverse_shapes: guarded J". Hammer_transl "J".
  idtac "inverse_shapes: guarded cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: guarded stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: guarded ev". Hammer_transl "ev".
  idtac "inverse_shapes: guarded vec". Hammer_transl "vec".
  idtac "inverse_shapes: guarded fin". Hammer_transl "fin".
  idtac "inverse_shapes: guarded lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: guarded evl". Hammer_transl "evl".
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
  idtac "inverse_shapes: closure packet". Hammer_transl "packet".
  idtac "inverse_shapes: closure rep". Hammer_transl "rep".
  idtac "inverse_shapes: closure J". Hammer_transl "J".
  idtac "inverse_shapes: closure cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: closure stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: closure ev". Hammer_transl "ev".
  idtac "inverse_shapes: closure vec". Hammer_transl "vec".
  idtac "inverse_shapes: closure fin". Hammer_transl "fin".
  idtac "inverse_shapes: closure lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: closure evl". Hammer_transl "evl".
  idtac "inverse_shapes: closure K". Hammer_transl "K".
  exact I.
Qed.
Unset Hammer ClosureGuards.

Unset Hammer InversionSimplification.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: unsimplified default bool". Hammer_transl "bool".
  idtac "inverse_shapes: unsimplified default True". Hammer_transl "True".
  idtac "inverse_shapes: unsimplified default tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: unsimplified default False". Hammer_transl "False".
  idtac "inverse_shapes: unsimplified default Empty_set".
  Hammer_transl "Empty_set".
  idtac "inverse_shapes: unsimplified default edata". Hammer_transl "edata".
  idtac "inverse_shapes: unsimplified default epred". Hammer_transl "epred".
  idtac "inverse_shapes: unsimplified default pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: unsimplified default pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: unsimplified default pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: unsimplified default rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: unsimplified default dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: unsimplified default pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: unsimplified default evn". Hammer_transl "evn".
  idtac "inverse_shapes: unsimplified default odn". Hammer_transl "odn".
  idtac "inverse_shapes: unsimplified default pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: unsimplified default packet". Hammer_transl "packet".
  idtac "inverse_shapes: unsimplified default rep". Hammer_transl "rep".
  idtac "inverse_shapes: unsimplified default J". Hammer_transl "J".
  idtac "inverse_shapes: unsimplified default cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: unsimplified default stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: unsimplified default ev". Hammer_transl "ev".
  idtac "inverse_shapes: unsimplified default vec". Hammer_transl "vec".
  idtac "inverse_shapes: unsimplified default fin". Hammer_transl "fin".
  idtac "inverse_shapes: unsimplified default lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: unsimplified default evl". Hammer_transl "evl".
  idtac "inverse_shapes: unsimplified default K". Hammer_transl "K".
  exact I.
Qed.

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: unsimplified guarded bool". Hammer_transl "bool".
  idtac "inverse_shapes: unsimplified guarded True". Hammer_transl "True".
  idtac "inverse_shapes: unsimplified guarded tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: unsimplified guarded False". Hammer_transl "False".
  idtac "inverse_shapes: unsimplified guarded Empty_set".
  Hammer_transl "Empty_set".
  idtac "inverse_shapes: unsimplified guarded edata". Hammer_transl "edata".
  idtac "inverse_shapes: unsimplified guarded epred". Hammer_transl "epred".
  idtac "inverse_shapes: unsimplified guarded pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: unsimplified guarded pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: unsimplified guarded pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: unsimplified guarded rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: unsimplified guarded dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: unsimplified guarded pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: unsimplified guarded evn". Hammer_transl "evn".
  idtac "inverse_shapes: unsimplified guarded odn". Hammer_transl "odn".
  idtac "inverse_shapes: unsimplified guarded pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: unsimplified guarded packet". Hammer_transl "packet".
  idtac "inverse_shapes: unsimplified guarded rep". Hammer_transl "rep".
  idtac "inverse_shapes: unsimplified guarded J". Hammer_transl "J".
  idtac "inverse_shapes: unsimplified guarded cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: unsimplified guarded stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: unsimplified guarded ev". Hammer_transl "ev".
  idtac "inverse_shapes: unsimplified guarded vec". Hammer_transl "vec".
  idtac "inverse_shapes: unsimplified guarded fin". Hammer_transl "fin".
  idtac "inverse_shapes: unsimplified guarded lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: unsimplified guarded evl". Hammer_transl "evl".
  idtac "inverse_shapes: unsimplified guarded K". Hammer_transl "K".
  exact I.
Qed.
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: unsimplified closure bool". Hammer_transl "bool".
  idtac "inverse_shapes: unsimplified closure True". Hammer_transl "True".
  idtac "inverse_shapes: unsimplified closure tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: unsimplified closure False". Hammer_transl "False".
  idtac "inverse_shapes: unsimplified closure Empty_set".
  Hammer_transl "Empty_set".
  idtac "inverse_shapes: unsimplified closure edata". Hammer_transl "edata".
  idtac "inverse_shapes: unsimplified closure epred". Hammer_transl "epred".
  idtac "inverse_shapes: unsimplified closure pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: unsimplified closure pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: unsimplified closure pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: unsimplified closure rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: unsimplified closure dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: unsimplified closure pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: unsimplified closure evn". Hammer_transl "evn".
  idtac "inverse_shapes: unsimplified closure odn". Hammer_transl "odn".
  idtac "inverse_shapes: unsimplified closure pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: unsimplified closure packet". Hammer_transl "packet".
  idtac "inverse_shapes: unsimplified closure rep". Hammer_transl "rep".
  idtac "inverse_shapes: unsimplified closure J". Hammer_transl "J".
  idtac "inverse_shapes: unsimplified closure cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: unsimplified closure stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: unsimplified closure ev". Hammer_transl "ev".
  idtac "inverse_shapes: unsimplified closure vec". Hammer_transl "vec".
  idtac "inverse_shapes: unsimplified closure fin". Hammer_transl "fin".
  idtac "inverse_shapes: unsimplified closure lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: unsimplified closure evl". Hammer_transl "evl".
  idtac "inverse_shapes: unsimplified closure K". Hammer_transl "K".
  exact I.
Qed.
Unset Hammer ClosureGuards.

Set Hammer InversionSimplification.
Hammer_cleanup.
Goal True.
  idtac "inverse_shapes: again bool". Hammer_transl "bool".
  idtac "inverse_shapes: again True". Hammer_transl "True".
  idtac "inverse_shapes: again tpred". Hammer_transl "tpred".
  idtac "inverse_shapes: again False". Hammer_transl "False".
  idtac "inverse_shapes: again Empty_set". Hammer_transl "Empty_set".
  idtac "inverse_shapes: again edata". Hammer_transl "edata".
  idtac "inverse_shapes: again epred". Hammer_transl "epred".
  idtac "inverse_shapes: again pparam". Hammer_transl "pparam".
  idtac "inverse_shapes: again pindex". Hammer_transl "pindex".
  idtac "inverse_shapes: again pbox". Hammer_transl "pbox".
  idtac "inverse_shapes: again rsym". Hammer_transl "rsym".
  idtac "inverse_shapes: again dindex". Hammer_transl "dindex".
  idtac "inverse_shapes: again pfirst". Hammer_transl "pfirst".
  idtac "inverse_shapes: again evn". Hammer_transl "evn".
  idtac "inverse_shapes: again odn". Hammer_transl "odn".
  idtac "inverse_shapes: again pchoice". Hammer_transl "pchoice".
  idtac "inverse_shapes: again packet". Hammer_transl "packet".
  idtac "inverse_shapes: again rep". Hammer_transl "rep".
  idtac "inverse_shapes: again J". Hammer_transl "J".
  idtac "inverse_shapes: again cfam". Hammer_transl "cfam".
  idtac "inverse_shapes: again stepv". Hammer_transl "stepv".
  idtac "inverse_shapes: again ev". Hammer_transl "ev".
  idtac "inverse_shapes: again vec". Hammer_transl "vec".
  idtac "inverse_shapes: again fin". Hammer_transl "fin".
  idtac "inverse_shapes: again lt2". Hammer_transl "lt2".
  idtac "inverse_shapes: again evl". Hammer_transl "evl".
  idtac "inverse_shapes: again K". Hammer_transl "K".
  exact I.
Qed.
