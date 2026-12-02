(* The templates of the inverses of families, printed by
   Hammer_spec_template: the guards of the parameters and the index formals,
   the subject and the atom of the family, and for each constructor its fields
   and payloads in telescope order, its index patterns, its spine and its
   recursive entries, each with whether it is at the same parameters as the
   family ("same" or "other"); then the template asked for a second time,
   refreshed;
   then the inductive of each constructor printed and whether it has a
   dependent field, whether the family is in the scope of the optional
   rules, the number of fields whose type is a function applied to a field
   that the simplification of the inverse solves, and last the clause
   estimate of the generic inverse, or "no inverse".  The part "estimates of
   the translation" prints, with Hammer_estimate_transl, the clause estimate
   of each axiom of the translation of a family.
   check-spec-template.sh reads the output, split at the lines
   "spec_template: <part>" the file prints; within a part, each family begins
   with the line "spec_template <family>" the command prints. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* A stuck index: neither [n * m] nor [S n + m] is a constructor
   application, and the second has a constructor head over a stuck term. *)
Inductive stepv : nat -> nat -> Prop :=
| st : forall n m, stepv (n * m) (S n + m).

(* A dependent field whose index is a field and whose other index is
   stuck. *)
Parameter jf : nat -> nat.
Parameter JB : nat -> Type.
Parameter JR : forall i, JB i -> Prop.
Inductive J : forall i, JB i -> Prop :=
| mkJ : forall n (x : JB (jf n)), JR (jf n) x -> J (jf n) x.

(* A constructor index with a parameter: [cons A x l]. *)
Inductive onlist (A : Type) : list A -> Prop :=
| onl : forall x l, onlist A l -> onlist A (x :: l).

(* A constructor index with a proof field, which the pattern drops. *)
Inductive pbox : Set := mkpbox : forall n, n <> 0 -> nat -> pbox.
Inductive onpbox : pbox -> Prop :=
| onp : forall n (h : n <> 0) m, onpbox (mkpbox n h m).

(* The constructor of a subset type, erased to its witness, is stuck. *)
Inductive onsig : {n : nat | n > 0} -> Prop :=
| ons : forall x (p : x > 0), onsig (exist _ x p).

(* An unsaturated constructor is stuck. *)
Inductive onfun : (nat -> nat) -> Prop := onf : onfun S.

(* A family with no parameter whose index type is [vec] at a proposition,
   at a constructor index whose arguments mix proofs and data. *)
Inductive onv : vec (0 = 0) 1 -> Prop :=
| onvc : onv (vcons (0 = 0) 0 eq_refl (vnil (0 = 0))).

(* A parameterised family, at a constructor index where its parameter is
   data and where it is a proposition. *)
Inductive pvec (A : Type) : nat -> Type :=
| pnil : pvec A 0
| pcons : forall n, A -> pvec A n -> pvec A (S n).
Inductive ondv : pvec nat 1 -> Prop :=
| odv : forall a, ondv (pcons nat 0 a (pnil nat)).
Inductive onpv : pvec (0 = 0) 1 -> Prop :=
| opv : onpv (pcons (0 = 0) 0 eq_refl (pnil (0 = 0))).

(* A family with a proof parameter, and one with a proof index. *)
Inductive pprm (n : nat) (h : n > 0) : nat -> Set :=
| pprma : forall m, m > n -> pprm n h m
| pprmb : pprm n h 0.
Inductive pidx : forall n : nat, n > 0 -> Set :=
| pidxc : forall n (h : n > 0), pidx n h.

(* A dependent pair of fields at an index, and a field whose type depends
   on another field through a redex. *)
Inductive onsigT : {n : nat & nat} -> Set :=
| onst : forall n m, onsigT (existT _ n m).
Inductive dfld : Set := dfc : forall n : nat, (fun _ : nat => bool) n -> dfld.

(* A mutual block nested through [list]: the field of [nd] is a list of the
   block, the field of [fc] a member. *)
Inductive tr : Set := nd : list tr -> tr
with fo : Set := fc : tr -> fo.

(* A field of a family of another block, and one of a family of the block.
   Both guards are expanded: the first has no recursive entry, and the
   second one that nothing is known of; with the constructors of those
   families hidden from the search they are atoms, and the entry of the one
   of the block is known. *)
Inductive hbox : nat -> Set := hboxc : forall n, hbox n.
Inductive usehb : Set := uh : hbox 0 -> usehb.
Inductive m1 : nat -> Set := m1c : forall n, m2 n -> m1 (S n)
with m2 : nat -> Set := m2c : forall n, m2 n.

(* A field of a family of the block at an equation, whose guard is expanded
   to the constructor of that family and its payload, a member of the block
   under an existential: a recursive entry that nothing is known of, and
   the equation is lifted once. *)
Inductive e1 : nat -> Type :=
| e1a : forall n, e2 (n = 0) -> e1 n
| e1b : e1 0
with e2 : Prop -> Type :=
| e2a : forall P : Prop, (exists x : e1 0, True) -> e2 P.

(* A coinductive family. *)
CoInductive cs : nat -> Type := ccons : forall n, cs (S n) -> cs n.

(* A dependent pair at an index. *)
Inductive pinned : {n : nat & fin n} -> Prop :=
| pin : pinned (existT _ 2 (F1 1)).

(* A declaration-level subset, an empty type, and a family whose field type
   holds a lambda, which the translation lifts. *)
Inductive possub : Set := mkpos : forall n, n > 0 -> possub.
Inductive emptyt : Set := .
Parameter Pl : (nat -> nat) -> Set.
Inductive lfam : nat -> Set := lc : forall n, Pl (fun x => x + n) -> lfam n.

(* Recursive occurrences with a proof argument that the translation keeps,
   a constant or a lemma application: every proof argument kept, of a
   predicate and of a data family, and one kept beside one dropped, a proof
   variable, where the retained arguments are not attributed. *)
Inductive pkq : forall n : nat, True -> Prop :=
| pkq0 : pkq 0 I
| pkqS : forall n, pkq n I -> pkq (S n) I.
Parameter pkl : forall n : nat, n = n.
Inductive pkd : forall n : nat, n = n -> Type :=
| pkd0 : pkd 0 eq_refl
| pkdS : forall n, pkd n (pkl n) -> pkd (S n) (pkl (S n)).
Inductive pkm : forall n : nat, True -> n = n -> Prop :=
| pkm0 : pkm 0 I eq_refl
| pkmS : forall n (h : n = n), pkm n I h -> pkm (S n) I eq_refl.

(* Fields whose types are functions of a field the index solves, a fixpoint
   at it, a definition at it and a fixpoint at a successor of it, beside a
   fixpoint at a closed term, a family at the field, and a fixpoint at a
   field the index does not solve. *)
Fixpoint ct (n : nat) : Type := match n with 0 => unit | S _ => bool end.
Definition cu (n : nat) : Type := ct n.
Inductive cfam : nat -> Type :=
| cft : forall n, ct n -> cfam n
| cfu : forall n, cu n -> cfam n
| cfp : forall k, ct (S k) -> cfam k
| cfz : forall n, ct 0 -> cfam n
| cff : forall n, fin n -> cfam n
| cfs : forall k, ct k -> cfam (S k).

(* A field whose type is a definition at the field the index solves, and
   whose guard, expanded, holds a typing atom at a type that mentions that
   field. *)
Definition csg (n : nat) : Type := {y : ct n | True}.
Inductive cf2 : nat -> Type := cfy : forall n, csg n -> cf2 n.

(* A [Prop]-sorted family with no parameter and no index, whose constructor
   has a field: its inverse is [$True] under the family's proposition, and
   reads no constructor. *)
Inductive npf : Prop := npc : nat -> npf.

(* A family whose constructor is hidden from the search. *)
Inductive sbox : nat -> Set := hiddenc : forall n, sbox (S n).

(* A family of a block hidden from the search, at a field of the other
   family of the block. *)
Inductive hsib1 : nat -> Set := hsib1c : forall n, hsib2 n -> hsib1 (S n)
with hsib2 : nat -> Set := hsib2c : forall n, hsib2 n.

(* Recursive occurrences typed by a let whose body is the family, which the
   translation turns into the atom of the family, at a field (lt2) and at a
   payload (evl): nothing is known of them. *)
Inductive lt2 : nat -> Type :=
| l0 : lt2 0
| l1 : forall n, (let k := n in lt2 k) -> lt2 (S n).
Inductive evl : nat -> Prop :=
| evl0 : evl 0
| evlS : forall n, (let k := n in evl k) -> evl (S (S n)).

(* Recursive occurrences at parameters other than those of the family
   (nu, non-uniform) and at the same ones, of the family itself (vec) and
   of the other family of a block (tre, fore). *)
Inductive nu (A : Type) (n : nat) : nat -> Type :=
| nu0 : nu A n n
| nu1 : forall m, nu (A * A) (S n) m -> nu A n (S m).
Inductive tre (A : Type) : Type := tnode : A -> fore A -> tre A
with fore (A : Type) : Type :=
| fnil : fore A
| fcons : tre A -> fore A -> fore A.

(* The index formal in the pieces of a branch, under a lifted symbol: in
   the stuck index of fnd, an abstraction over its field, and in the guard
   of the field of bc whose type is a product over the field the index
   solves. *)
Inductive fni : (nat -> nat) -> Type :=
| fnc : forall f : nat -> nat, f 0 = 0 -> fni f
| fnd : forall f, fni f -> fni (fun x => S (f x)).
Inductive bnd : nat -> Type :=
| bc : forall n, (forall m, m < n -> nat) -> (exists k, k = n) -> bnd n
| bd : forall n, bnd n -> bnd (S n).

Goal True. idtac "spec_template: families". exact I. Qed.
Hammer_spec_template "ev".
Hammer_spec_template "fin".
Hammer_spec_template "vec".
Hammer_spec_template "packet".
Hammer_spec_template "stepv".
Hammer_spec_template "J".
Hammer_spec_template "dpair".
Hammer_spec_template "onlist".
Hammer_spec_template "onpbox".
Hammer_spec_template "onsig".
Hammer_spec_template "onfun".
Hammer_spec_template "onv".
Hammer_spec_template "pvec".
Hammer_spec_template "ondv".
Hammer_spec_template "onpv".
Hammer_spec_template "pprm".
Hammer_spec_template "pidx".
Hammer_spec_template "pinned".
Hammer_spec_template "onsigT".
Hammer_spec_template "dfld".
Hammer_spec_template "tr".
Hammer_spec_template "fo".
Hammer_spec_template "e1".
Hammer_spec_template "cs".
Hammer_spec_template "usehb".
Hammer_spec_template "m1".
Hammer_spec_template "possub".
Hammer_spec_template "emptyt".
Hammer_spec_template "bool".
Hammer_spec_template "eq".
Hammer_spec_template "pkq".
Hammer_spec_template "pkd".
Hammer_spec_template "pkm".
Hammer_spec_template "cfam".
Hammer_spec_template "cf2".
Hammer_spec_template "npf".

(* The families whose proof arguments the translation keeps are
   translated. *)
Goal True. idtac "spec_template: kept proofs translated". exact I. Qed.
Hammer_transl "pkq".
Hammer_transl "pkd".
Hammer_transl "pkm".

(* A name that is not an inductive is reported. *)
Goal True. idtac "spec_template: not an inductive". exact I. Qed.
Hammer_spec_template "nat_rect".

(* Each template follows the settings at the time it is printed. *)
Goal True. idtac "spec_template: index terms unset". exact I. Qed.
Unset Hammer IndexTerms.
Hammer_spec_template "stepv".
Goal True. idtac "spec_template: index terms set". exact I. Qed.
Set Hammer IndexTerms.
Hammer_spec_template "stepv".
Goal True. idtac "spec_template: guard omission unset". exact I. Qed.
Unset Hammer InversionGuardOmission.
Hammer_spec_template "fin".
Goal True. idtac "spec_template: guard omission set". exact I. Qed.
Set Hammer InversionGuardOmission.
Hammer_spec_template "fin".

(* Printing a template adds nothing to a later translation but the lifts it
   caches, whose axioms the translation states as it would have. *)
Hammer_cleanup.
Goal True. idtac "spec_template: translation alone". exact I. Qed.
Hammer_transl "lfam".
Goal True. idtac "spec_template: template". exact I. Qed.
Hammer_cleanup.
Hammer_spec_template "lfam".
Goal True. idtac "spec_template: translation after the template". exact I. Qed.
Hammer_transl "lfam".
Goal True. idtac "spec_template: hidden constructor". exact I. Qed.

Add Search Blacklist "hiddenc" "hboxc" "m2c" "hsib2".
Hammer_cleanup.
Hammer_spec_template "sbox".
Hammer_spec_template "usehb".
Hammer_spec_template "m1".
Hammer_spec_template "hsib1".
Remove Search Blacklist "hiddenc" "hboxc" "m2c" "hsib2".
Goal True. idtac "spec_template: recursive occurrences". exact I. Qed.
Hammer_cleanup.
Hammer_spec_template "lt2".
Hammer_spec_template "evl".
Hammer_spec_template "nu".
Hammer_spec_template "tre".
Hammer_spec_template "fore".
Hammer_spec_template "fni".
Hammer_spec_template "bnd".

(* The clause estimate of each axiom of a translation, the generic inverse
   among them. *)
Goal True. idtac "spec_template: estimates of the translation". exact I. Qed.
Hammer_cleanup.
Hammer_estimate_transl "ev".
Hammer_estimate_transl "fin".
Hammer_estimate_transl "vec".
Hammer_estimate_transl "cfam".
Hammer_estimate_transl "npf".
Hammer_estimate_transl "emptyt".
