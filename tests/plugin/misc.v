From Hammer Require Import Hammer.

Hammer_version.
Hammer_objects.

Set Hammer ReconstrRetries 2.
Unset Hammer ReconstrRetries.

Set Hammer SAutoLimit 0.

From Stdlib Require NArith.Ndec.

Lemma Nleb_alt :
  forall b a c : BinNums.N, Ndec.Nleb b c = BinNat.N.leb b c /\ Ndec.Nleb a b = BinNat.N.leb a b.
Proof.
  hammer.
Qed.

From Stdlib Require NArith.BinNat.

Lemma setbit_iff : forall m a n : BinNums.N,
                     n = m \/ true = BinNat.N.testbit a m <->
                     BinNat.N.testbit (BinNat.N.setbit a n) m = true.
Proof.
  hammer.
Qed.

Lemma in_int_p_Sq : forall r p q a : nat, a >= 0 ->
                      Between.in_int p (S q) r -> Between.in_int p q r \/ r = q \/ a = 0.
Proof.
  hammer.
Qed.

From Stdlib Require Reals.Rminmax.

Lemma min_spec_1 : forall n m : Rdefinitions.R,
                   (Rdefinitions.Rle m n /\ Rbasic_fun.Rmin m m = m) \/
                   (Rdefinitions.Rlt n m /\ Rbasic_fun.Rmin m n = n).
Proof.
  hammer.
Qed.

Lemma min_spec_2 : forall n m : Rdefinitions.R,
                   (Rdefinitions.Rle m n /\ Rbasic_fun.Rmin m n = m) \/
                   (Rdefinitions.Rlt n m /\ Rbasic_fun.Rmin m n = n).
Proof.
  hammer.
Qed.

From Stdlib Require Reals.Rpower.

Lemma exp_Ropp
     : forall x y : Rdefinitions.R,
       Rdefinitions.Rinv (Rtrigo_def.exp x) = Rtrigo_def.exp (Rdefinitions.Ropp x).
Proof.
  hammer.
Qed.

(*
Lemma leb_compare2 : forall m n : nat,
                      PeanoNat.Nat.leb n m = true <->
                      (PeanoNat.Nat.compare n m = Lt \/ PeanoNat.Nat.compare n m = Eq).
Proof.
  assert (forall c : Datatypes.comparison, c = Eq \/ c = Lt \/ c = Gt) by sauto inverting Datatypes.comparison.
  (* Reconstr.yelles can do it. Reason: different cost model *)
  hammer.
Qed.
*)

Lemma leb_1 : forall m n : nat, PeanoNat.Nat.leb m n = true <-> m <= n.
Proof.
  hammer.
Qed.

Lemma leb_2 : forall m n : nat, PeanoNat.Nat.leb m n = false <-> m > n.
Proof.
  hammer.
Qed.

(* A family with indices that a definition hides has its declared type *)
Section Hidden_indices.
#[local] Set Hammer SAutoLimit 0.
Definition crel (A : Type) := A -> A -> Type.
Inductive cplus (A : Type) (R : crel A) : crel A :=
| cplus_one : forall x y, R x y -> cplus A R x y
| cplus_step : forall x y z, R x y -> cplus A R y z -> cplus A R x z.

Lemma hidden_indices : forall good : (forall A, crel A -> Prop),
  (forall A (R : crel A), good A R) ->
  forall A (R : crel A), good A (cplus A R).
Proof.
  hammer.
Qed.
End Hidden_indices.

Lemma in_int_lt2 : forall p q r : nat, Between.in_int p q r -> q >= p /\ r >= p /\ r <= q.
Proof.
  hammer.
Qed.

Lemma nat_compare_eq : forall n m : nat, PeanoNat.Nat.compare n m = Eq <-> n = m.
Proof.
  hammer.
Qed.

(* Primitive arrays *)
From Corelib Require PrimArray PrimInt63.

Section Arrays.
Import PrimArray PrimInt63.
Local Open Scope array_scope.
#[local] Set Hammer SAutoLimit 0.
Parameter P Q : array nat -> Prop.
Axiom P_lit : P [| 1; 2 | 0 |].
Axiom P_Q : forall s, P s -> Q s.

Lemma array_axiom : Q [| 1; 2 | 0 |].
Proof.
  hammer.
Qed.

Lemma array_get : (forall (a : array nat) i x, get (set a i x) i = x) ->
  get [| 1; 2 | 0 |] 1 = 2.
Proof.
  hammer.
Qed.

Lemma array_default : P (make 2 0) -> Q [| 0; 0 | 0 |].
Proof.
  hammer.
Qed.

Lemma array_hyp : forall n, P [| 1; n | 0 |] -> Q [| 1; n | 0 |].
Proof.
  hammer.
Qed.
End Arrays.
