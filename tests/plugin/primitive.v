From Hammer Require Import Hammer.

Set Hammer SAutoLimit 0.

From Corelib Require PrimInt63 PrimFloat PrimString PrimArray.
From Stdlib Require Uint63.
From Stdlib Require Import BinInt.

(* Primitive literals: they differ, and the operations on them and the functions
   defined with these compute. *)
Section Primitive.

Import PrimInt63 PrimFloat PrimString.

Variables (P : int -> Prop) (PF : float -> Prop) (PS : string -> Prop).

Local Open Scope uint63_scope.

Goal 5 = 6 -> False. Proof. hammer. Qed.
Goal P 5 -> P (PrimInt63.add 2 3). Proof. hammer. Qed.
Goal P (PrimInt63.add (PrimInt63.mul 2 3) 1) -> P 7. Proof. hammer. Qed.
Goal (forall x, PrimInt63.ltb x 3 = true -> P x) -> P 2. Proof. hammer. Qed.
Goal Uint63.to_Z 5 = 5%Z. Proof. hammer. Qed.
Goal P 5 -> P (Uint63.of_Z 5%Z). Proof. hammer. Qed.
Definition table := PrimArray.set (PrimArray.make 3 1) 1 2.
Goal P 2 -> P (PrimArray.get table 1). Proof. hammer. Qed.

Local Open Scope float_scope.

Goal 0 = -0 -> False. Proof. hammer. Qed.
Goal PF 0.75 -> PF (PrimFloat.add 0.5 0.25). Proof. hammer. Qed.
Goal (forall x, PrimFloat.ltb x 3 = true -> PF x) -> PF 2. Proof. hammer. Qed.

Local Open Scope pstring_scope.

Goal "a" = "b" -> False. Proof. hammer. Qed.
Goal PS (cat "a" "b") -> PS "ab". Proof. hammer. Qed.
Goal (forall s, length s = 2%uint63 -> PS s) -> PS "ab". Proof. hammer. Qed.

End Primitive.

(* Lemmas with an operation on several variables: the literals at which it is
   needed are in the other terms of the lemma. *)
Module Instances.
Import PrimInt63.
Local Open Scope uint63_scope.
#[local] Set Hammer SAutoLimit 0.
Parameters (P Q : int -> Prop) (R : int -> int -> Prop) (V : nat -> list int -> Prop).

Goal (forall x y, ltb x y = true -> R x y) -> R 2 3. Proof. hammer. Qed.
Goal forall S : int -> int -> Prop,
  (forall x y, eqb (land x y) 1 = true -> S x y) -> S 5 3.
Proof. hammer. Qed.
Goal (forall x y z, P x -> P y -> Q z -> ltb (add x y) z = true -> R x z) ->
  P 2 -> P 3 -> Q 7 -> R 2 7.
Proof. hammer. Qed.
Goal (forall n x y, V (S n) (x :: y :: nil) /\ ltb x y = true -> R x y) ->
  P 1 /\ V 4 (2 :: 3 :: nil) -> R 2 3.
Proof. hammer. Qed.
(* The second lemma is needed at a value that the first one gives. *)
Goal forall A : Prop, (forall x, P x -> Q (add x 1)) ->
  (forall x, Q x -> ltb x 9 = true -> A) -> P 2 -> A.
Proof. hammer. Qed.

(* The literals reach the operation through another lemma, or the variables are
   arguments of a constructor or of a [let], or the parameter of a record. *)
Parameter D : int -> int -> Prop.
Goal (forall x y, D x y -> R x y) -> (forall x y, ltb y x = true -> D x y) -> R 4 2.
Proof. hammer. Qed.
Goal (forall x y, ltb (fst (x, y)) 9 = true -> R x y) -> R 2 3. Proof. hammer. Qed.
Goal (forall x y, (let z := add x y in ltb z 9 = true) -> R x y) -> R 2 3.
Proof. hammer. Qed.
Record cfg (n : int) := Cfg { width : int; height : int }.
Parameter ok : forall n, cfg n -> Prop.
Goal (forall n c, ltb (mul n (width n c)) 99 = true -> ok n c) -> ok 3 (Cfg 3 4 5).
Proof. hammer. Qed.

(* What is applied to the value of an operation is evaluated as well. *)
Import Uint63Axioms.
Local Open Scope Z_scope.
Parameter T : Z -> Prop.
Goal (forall x y, to_Z x + to_Z y < wB -> R x y) -> R 2 3. Proof. hammer. Qed.
Goal (forall x y, ~ to_Z x <= to_Z y -> R x y) -> R 3 2. Proof. hammer. Qed.
Goal (forall x y, T (to_Z x * to_Z y) -> R x y) ->
  (forall z, z + 1 < 8 -> T z) -> R 2 3.
Proof. hammer. Qed.
End Instances.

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

(* The operations compute, also when the elements are not literals. *)
Goal forall n, get [| 1; S n | 0 |] 1 = S n. Proof. hammer. Qed.
Goal forall A (x y : A), length [| x; y | x |] = 2%uint63. Proof. hammer. Qed.
End Arrays.
