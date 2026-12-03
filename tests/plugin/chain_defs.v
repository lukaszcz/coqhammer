(* The families of the chains of local facts, which local_facts.v and
   local_facts_clauses.v dump problems over and spec_replay.v and
   spec_reconstr.v reconstruct goals over; this file only declares. *)

(* tw has two recursive fields, the indices swapped; gw true at S (S k)
   has gwt alone, whose field gw false at S k has gw1 and gw2; the
   recursive field of nd is at a fresh index; evn and odd, and evl and
   odl, are mutual, odl with a field bool -> A, whose typing at
   A := nat -> nat its template lifts; pp has a proof parameter, which
   each layer of its chain states; ta, tb and tc are mutual, tb and tc
   with the fields bool -> A and nat -> A, whose typings at
   A := nat -> nat their templates lift, and with two constructors each,
   so that one survives at S x and both at x. *)
Inductive tw : nat -> nat -> Prop :=
| tw0 : tw 0 0
| twS : forall n m, tw n m -> tw m n -> tw (S n) (S m).
Inductive gw : bool -> nat -> Set :=
| gwt : forall n, gw false n -> gw true (S n)
| gw1 : forall n, gw false (S n)
| gw2 : forall n, gw false n -> gw false (S n).
Inductive nd : nat -> Prop :=
| nd0 : nd 0
| ndS : forall n m, nd m -> nd (S n).
Inductive evn : nat -> Prop :=
| evn0 : evn 0
| evnS : forall n, odd n -> evn (S n)
with odd : nat -> Prop :=
| oddS : forall n, evn n -> odd (S n).
Inductive evl (A : Type) : nat -> Type :=
| evl0 : evl A 0
| evlS : forall n, odl A n -> evl A (S n)
with odl (A : Type) : nat -> Type :=
| odlS : forall n, (bool -> A) -> evl A n -> odl A (S n).
Inductive pp (P : Prop) : nat -> Prop :=
| pp0 : pp P 0
| ppS : forall n, P -> pp P n -> pp P (S (S n)).
Inductive ta (A : Type) : nat -> nat -> Prop :=
| taS : forall n m, tb A n -> tc A m -> ta A (S n) (S m)
with tb (A : Type) : nat -> Prop :=
| tb0 : tb A 0
| tbS : forall n, (bool -> A) -> nd n -> tb A (S n)
with tc (A : Type) : nat -> Prop :=
| tc0 : tc A 0
| tcS : forall n, (nat -> A) -> nd n -> tc A (S n).
