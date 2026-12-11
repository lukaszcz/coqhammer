(* The covers of families, printed by Hammer_spec_cover: the positions of
   the informative indices, then one line per leaf in ordinal order, with
   its targets, its candidate (the surviving constructors, the constructors
   eliminated and the fields solved beyond the generic inverse, whether a
   survivor rests on dependent injectivity, the size and the clause
   estimate of the rule), why it was not split and whether its rule is
   emitted under Hammer PredicatePatternRules, "emit=yes" or
   "emit=no:<reason>", followed by the rule of the candidate, and last
   the charge of the family against its
   allowances, the work and the depth limit; or "not eligible:
   <reason>".  Hammer_spec_limits sets a bound of the cover
   and prints them all; Hammer_spec_stats prints the number of covers
   computed since it was last called.  check-spec-cover.sh reads the
   output, split at the lines "spec_cover: <part>" the file prints; within
   a part, each family begins with the line "spec_cover <family>" the
   command prints.  The covers are kept with the caches of the
   declarations, so a change of a bound or of a switch is followed by
   Hammer_cleanup; the bounds are put back, and the last command prints
   them. *)

From Hammer Require Import Hammer.
Require Import spec_defs.

(* A type index and a term index: only the term position is split. *)
Inductive tyterm : Type -> nat -> Prop :=
| tt0 : tyterm nat 0
| tt1 : forall n, tyterm bool (S n).

(* Only type indices: the root stays alone. *)
Inductive tyonly : Type -> Prop :=
| tonat : tyonly nat
| tobool : tyonly bool.

(* An index typed by a parameter is not stable, and is never split; the
   other position is. *)
Inductive mixed (A : Type) : A -> nat -> Prop :=
| mx : forall a, mixed A a 0.

(* No stable index at all. *)
Inductive onpar (A : Type) : A -> Prop :=
| onpc : forall a, onpar A a.

(* An index whose type is indexed: [f] is demanded, and not split. *)
Inductive onf (n : nat) : fin (S n) -> Prop :=
| onf1 : onf n (F1 n).

(* An index whose type has a constructor hidden from the search. *)
Inductive hcol : Set := hred : hcol | hblue : nat -> hcol.
Inductive oncol : hcol -> Prop :=
| onred : oncol hred.

(* A wide judgment: ten constructors, each at its own index head. *)
Inductive tm10 : Set :=
| k1 : nat -> tm10 | k2 : nat -> tm10 | k3 : nat -> tm10
| k4 : nat -> tm10 | k5 : nat -> tm10 | k6 : nat -> tm10
| k7 : nat -> tm10 | k8 : nat -> tm10 | k9 : nat -> tm10
| k10 : nat -> tm10.
Inductive ok10 : tm10 -> Prop :=
| o1 : forall n, P n -> ok10 (k1 n) | o2 : forall n, P n -> ok10 (k2 n)
| o3 : forall n, P n -> ok10 (k3 n) | o4 : forall n, P n -> ok10 (k4 n)
| o5 : forall n, P n -> ok10 (k5 n) | o6 : forall n, P n -> ok10 (k6 n)
| o7 : forall n, P n -> ok10 (k7 n) | o8 : forall n, P n -> ok10 (k8 n)
| o9 : forall n, P n -> ok10 (k9 n) | o10 : forall n, P n -> ok10 (k10 n).

(* Constructors that survive in many leaves: each fixes one position at 0
   and leaves the others free, and one fixes none. *)
Inductive tri : nat -> nat -> nat -> Prop :=
| ta : forall b c, tri 0 b c
| tb : forall a c, tri a 0 c
| tc : forall a b, tri a b 0
| td : forall a b c, P a -> P b -> P c -> tri a b c.

(* Not eligible: a subset and an empty type. *)
Inductive possub : Set := mkpos : forall n, n > 0 -> possub.
Inductive emptyt : Set := .

(* An index of an inductive whose arity is a definition, which the
   reading of the arity does not unfold: J 0 applies J to more arguments
   than its arity binds, and is not stable. *)
Definition Arr := nat -> Set.
Inductive J : Arr := j0 : J 0 | j1 : forall n, J (S n).
Inductive onj : J 0 -> Prop := oj : onj j0.

(* An inductive hidden from the search is not one of the declarations. *)
Inductive hidden_ind : nat -> Prop := hid : hidden_ind 0.

(* Indices of a type at a parameter.  [lst]: nil meets lnil with nothing
   left to state, and cons a (cons b l) meets lcons with its fields solved
   and the equation b = a left, after a split of the tail that the cons
   leaf demands. *)
Inductive lst (A : Type) : list A -> Prop :=
| lnil : lst A nil
| lcons : forall a l, lst A l -> lst A (cons a (cons a l)).

(* A field of the parameter's type and a recursive field. *)
Inductive nodupl (A : Type) : list A -> Prop :=
| nd0 : nodupl A nil
| nd1 : forall a l, nodupl A l -> nodupl A (cons a l).

(* A list of lists: the head of a cons is split at the type list A. *)
Inductive llst (A : Type) : list (list A) -> Prop :=
| ll0 : llst A nil
| ll1 : forall a l, llst A l -> llst A (cons (cons a nil) l).

(* A list of numbers: the head of a cons is split at nat. *)
Inductive lnat : list nat -> Prop :=
| ln0 : lnat nil
| ln1 : forall n l, lnat l -> lnat (cons (S n) l).

(* An index of a type with a function parameter: the leaf states the lift
   of the function. *)
Inductive ond : dpair nat (fun _ => nat) -> Prop :=
| od : forall n, ond (dp nat (fun _ => nat) 0 n).

Goal True. idtac "spec_cover: families". exact I. Qed.
Hammer_spec_cover "ev".
Hammer_spec_cover "fin".
Hammer_spec_cover "vec".
Hammer_spec_cover "tyterm".
Hammer_spec_cover "tyonly".
Hammer_spec_cover "mixed".
Hammer_spec_cover "onf".
Hammer_spec_cover "oncol".
Hammer_spec_cover "ok10".
Hammer_spec_cover "tri".

Goal True. idtac "spec_cover: not eligible". exact I. Qed.
Hammer_spec_cover "bool".
Hammer_spec_cover "possub".
Hammer_spec_cover "emptyt".
Hammer_spec_cover "nat".
Hammer_spec_cover "onpar".
Hammer_spec_cover "onj".
Hammer_spec_cover "f".
Add Search Blacklist "hidden_ind".
Hammer_cleanup.
Hammer_spec_cover "hidden_ind".
Remove Search Blacklist "hidden_ind".
Hammer_cleanup.

Goal True. idtac "spec_cover: hidden constructor". exact I. Qed.
Add Search Blacklist "hblue".
Hammer_cleanup.
Hammer_spec_cover "oncol".
Remove Search Blacklist "hblue".
Hammer_cleanup.

Goal True. idtac "spec_cover: parameters". exact I. Qed.
Hammer_spec_cover "lst".
Hammer_spec_cover "nodupl".
Hammer_spec_cover "llst".
Hammer_spec_cover "lnat".
Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Hammer_spec_cover "lst".
Hammer_spec_cover "nodupl".
Hammer_spec_cover "llst".
Hammer_spec_cover "lnat".
Set Hammer InversionGuardOmission.
Hammer_cleanup.

Goal True. idtac "spec_cover: limits". exact I. Qed.
Hammer_spec_limits "bogus" 1.
Hammer_spec_limits "depth" -1.
Hammer_spec_limits "depth" 1.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_limits "depth" 2.
Hammer_spec_limits "family_clause_factor" 2.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_limits "family_clause_factor" 4.
Hammer_spec_limits "family_size_factor" 1.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_cover "tri".
Hammer_spec_limits "family_size_factor" 2.
Hammer_cleanup.
Hammer_spec_cover "tri".
Hammer_spec_cover "ok10".
Hammer_spec_limits "family_size_factor" 4.
Hammer_spec_limits "cover_work" 60.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_limits "cover_work" 5.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_limits "cover_work" 16384.

Goal True. idtac "spec_cover: refused split". exact I. Qed.
Hammer_cleanup.
Hammer_spec_cover "ond".
Hammer_spec_limits "family_size_factor" 1.
Hammer_cleanup.
Hammer_spec_cover "ond".
Hammer_spec_limits "family_size_factor" 4.
Hammer_cleanup.

(* The covers computed on demand, counted with Hammer LocalFacts unset,
   since the subject of this part is the cover; the templates of the local
   facts, which Hammer_spec_stats counts too, are the subject of
   local_facts.v. *)
Unset Hammer LocalFacts.
Goal True. idtac "spec_cover: on demand". exact I. Qed.
Hammer_cleanup.
Hammer_spec_stats.
Goal forall n (v : vec nat n), ev n -> ev n.
Proof. intros n v h. hammer_dump "spec-cover.p". Abort.
Hammer_spec_stats.
Hammer_spec_cover "ev".
Hammer_spec_stats.
Hammer_spec_cover "ev".
Hammer_spec_stats.
Set Hammer LocalFacts.

Goal True. idtac "spec_cover: determinism". exact I. Qed.
Hammer_cleanup.
Hammer_spec_cover "ev".
Hammer_spec_cover "ev".
Hammer_cleanup.
Hammer_spec_cover "fin".
Hammer_spec_cover "tri".
Hammer_spec_cover "ev".
Hammer_spec_stats.
Hammer_spec_limits "depth" 2.
