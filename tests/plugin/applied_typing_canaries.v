(* Positive canaries of applied typing, over the definitions of
   applied_typing_defs.v.  check-consistency.sh compiles both files in this
   directory, checks that each problem holds the formulas its proof needs,
   also with no prover, and asserts that E or Vampire proves it.  Each goal is dumped with
   every guard of the inversion axioms present, and with Hammer LocalFacts
   unset: the local facts of the hypotheses w and u state the conjectures
   of m01, m02 and a01, which would then hold whether or not the applied
   typing gives the guards.

   A type parameter instantiated with a compound type: the inverse of vec is
   used at vec (vec A m) and vec (list nat), whose typing guards Type(vec A m)
   and Type(list nat) follow from the applied typing of the type formers. *)

From Hammer Require Import Hammer.
From Stdlib Require Import List Arith.
Require Import applied_typing_defs.

Set Hammer Predictions 1024.
Unset Hammer InversionGuardOmission.
Unset Hammer LocalFacts.

Goal forall (A : Type) (m n : nat) (w : vec (vec A m) (S n)),
  exists (r : vec A m) (t : vec (vec A m) n), w = vcons r t.
Proof. intros A m n w. hammer_dump "applied-typing-m01.p". Abort.

Goal forall (n : nat) (w : vec (list nat) (S n)),
  exists r (t : vec (list nat) n), w = vcons r t.
Proof. intros n w. hammer_dump "applied-typing-m02.p". Abort.

(* The membership of a function application: vlen_spec applies to vapp u v
   at the index n + m through the applied typing of vapp and Nat.add. *)
Goal forall (A : Type) (n m : nat) (u : vec A n) (v : vec A m),
  vlen (vapp u v) = n + m.
Proof. intros A n m u v. hammer_dump "applied-typing-f01.p". Abort.

(* The rule of vec at its pattern vec A (S k), with the guards stated: at
   the index S n + m, which the definition of Nat.add makes S (n + m), it
   gives the spine of u. *)
Set Hammer DataPatternRules.
Goal forall (A : Type) (n m : nat) (u : vec A (S n + m)),
  exists x t, u = @vcons A (n + m) x t.
Proof. intros A n m u. hammer_dump "applied-typing-a01.p". Abort.
Unset Hammer DataPatternRules.
