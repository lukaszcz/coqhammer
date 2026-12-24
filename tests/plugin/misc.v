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

(* Goals with existential variables: the witness comes from a hypothesis, the
   hypothesis mentions one, and its context has a variable bound in the goal. *)
Section Evars.
  #[local] Set Hammer SAutoLimit 0.
  Variables Q R : nat -> nat -> Prop.
  Hypothesis R_trans : forall x y z, R x y -> R y z -> R x z.

  Lemma evar_any : forall n, (forall k, Q n k) -> exists m, Q m 3.
  Proof. intros n h. eexists. hammer. Qed.

  Lemma evar_two : forall a b, Q a b -> (forall x y, Q x y -> R y x) -> exists m k, R m k /\ Q k m.
  Proof. intros a b h h1. do 2 eexists. hammer. Qed.

  Lemma evar_transitivity : forall a b c, R a b -> R b c -> R a c.
  Proof. intros a b c h h1. eapply R_trans. hammer. hammer. Qed.

  Lemma evar_defined : forall a, Q a 5 -> (forall x, Q x 5 -> R x x) -> exists m, R m a.
  Proof. intros a h h1. evar (m : nat). exists m. hammer. Qed.

  Lemma evar_in_hyp : forall a, (forall x y, Q x y -> R y x) -> (forall x, Q x (S x)) -> R (S a) a.
  Proof. intros a h h1. epose proof (h _ _ (h1 _)) as h2. clear h h1. hammer. Qed.

  Lemma evar_context : forall n, (forall k, Q k (S k)) -> exists m, Q n m.
  Proof. intros n h. eexists. revert n. hammer. Qed.

  Lemma evar_applied : (forall n, Q n n) -> exists f, forall n, Q n (f n).
  Proof. intro h. eexists. intro n. hammer. Qed.

  Lemma evar_constant : forall n, Q 0 7 -> (forall k m, Q k m -> Q (S k) m) -> exists m, Q n m.
  Proof. intros n h h1. eexists. induction n. 2: hammer. Abort.

  (* A reconstruction tactic fails here with an assertion of Rocq. *)
  Lemma evar_assertion : forall a, (forall x y, Q x y -> x = 7 -> R y a) ->
    exists m k, (Q m a -> k = m -> m = 7 -> R a a) /\ k = 7.
  Proof. intros a h. do 2 eexists. split. intros. hammer. reflexivity. Qed.
End Evars.

(* The proof uses a universe polymorphic lemma. *)
#[universes(polymorphic)] Axiom Good : forall A : Type, A -> Prop.
#[universes(polymorphic)] Axiom good_pair : forall (A : Type) (x : A), Good (A * A) (x, x).

Lemma polymorphic_lemma : forall n : nat, Good (nat * nat) (n, n).
Proof. hammer. Qed.

(* A proof given to a function is erased as in the definition of the function,
   whether it is a hypothesis, a lemma, a function or a field; at a parameter of
   a variable type it stays. *)
Module ProofArguments.

Set Hammer SAutoLimit 0.

Axiom A : Type.
Axiom Q : A -> Prop.
Axiom f : A -> A -> A.
Axiom a : A.
Axiom q : forall x, Q x.
Definition g (x : A) (h : Q x) := f x x.
Definition g' (h : forall x, Q x) (x : A) := f x a.
Definition second {X Y : Type} (x : X) (y : Y) := y.
Record C := { e : A; law : Q e }.

Goal forall h : Q a, g a h = f a a.
Proof.
  intro h; hammer.
Qed.

Goal g a (q a) = f a a.
Proof.
  hammer.
Qed.

Goal g' (fun x => q x) a = f a a.
Proof.
  hammer.
Qed.

Goal e {| e := a; law := q a |} = a.
Proof.
  hammer.
Qed.

Goal second (q a) 3 = 3.
Proof.
  hammer.
Qed.

End ProofArguments.
