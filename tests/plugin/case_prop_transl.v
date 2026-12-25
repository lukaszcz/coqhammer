(* Goals about propositions defined by case expressions. *)

From Hammer Require Import Hammer.

Definition case_prop (n : nat) : Prop :=
  match n with
  | O => True
  | S _ => False
  end.

Definition compound_case_prop (n : nat) : Prop :=
  match S n with
  | O => True
  | S _ => False
  end.

Definition false_case_prop (h : False) : Prop :=
  match h with end.

Definition eq_case_prop (A : Type) (x y : A) (e : x = y) : Prop :=
  match e with
  | eq_refl => True
  end.

Definition two_false_case_props (h1 h2 : False) : Prop :=
  (match h1 with end) /\ (match h2 with end).

Definition sumbool_case_prop (P Q : Prop) (s : {P} + {Q}) : Prop :=
  match s with
  | left _ => P
  | right _ => Q
  end.

Inductive case_vec (A : Type) : nat -> Type :=
| case_vnil : case_vec A O
| case_vcons : forall n, A -> case_vec A n -> case_vec A (S n).

Definition vec_case_prop (A : Type) (n : nat) (v : case_vec A n) : Prop :=
  match v with
  | case_vnil _ => True
  | case_vcons _ _ _ _ => False
  end.

Axiom compound_eq_proof : forall (A : Type) (x : A), x = x.

Definition compound_eq_case_prop (A : Type) (x : A) : Prop :=
  match compound_eq_proof A x with
  | eq_refl => True
  end.

Axiom proof_choice : bool.
Axiom left_eq_proof : forall (A : Type) (x : A), x = x.
Axiom right_eq_proof : forall (A : Type) (x : A), x = x.

Definition nested_eq_case_prop (A : Type) (x : A) : Prop :=
  match (if proof_choice then left_eq_proof A x else right_eq_proof A x) with
  | eq_refl => True
  end.

Axiom false_id : False -> False.

Definition compound_false_case_prop (h : False) : Prop :=
  match false_id h with end.

Inductive prop_case_box : Type :=
| prop_case_left
| prop_case_right.

Definition prop_case_only (b : prop_case_box) : Prop :=
  match b with
  | prop_case_left => True
  | prop_case_right => False
  end.

(* The goal about it does not mention [prop_case_box], whose axioms its proof
   needs. *)
Definition prop_case_closed : Prop :=
  match prop_case_left with
  | prop_case_left => True
  | prop_case_right => False
  end.

Set Hammer SAutoLimit 0.

Goal case_prop O.
Proof. hammer. Qed.

Goal forall n, ~ case_prop (S n).
Proof. hammer. Qed.

Goal forall n, ~ compound_case_prop n.
Proof. hammer. Qed.

Goal forall h : False, ~ false_case_prop h.
Proof. hammer. Qed.

Goal forall (A : Type) (x : A), eq_case_prop A x x eq_refl.
Proof. hammer. Qed.

Goal forall h1 h2 : False, ~ two_false_case_props h1 h2.
Proof. hammer. Qed.

Goal forall (P Q : Prop) (p : P), sumbool_case_prop P Q (left p).
Proof. hammer. Qed.

Goal forall (P Q : Prop) (s : {P} + {Q}), sumbool_case_prop P Q s -> P \/ Q.
Proof. hammer. Qed.

Goal forall A, vec_case_prop A O (case_vnil A).
Proof. hammer. Qed.

Goal forall A n x v, ~ vec_case_prop A (S n) (case_vcons A n x v).
Proof. hammer. Qed.

Goal forall A n (v : case_vec A n), vec_case_prop A n v -> n = O.
Proof. hammer. Qed.

Goal forall (A : Type) (x : A), compound_eq_case_prop A x.
Proof. hammer. Qed.

Goal forall (A : Type) (x : A), nested_eq_case_prop A x.
Proof. hammer. Qed.

Goal forall h : False, ~ compound_false_case_prop h.
Proof. hammer. Qed.

Goal forall b, prop_case_only b -> b = prop_case_left.
Proof. hammer. Qed.

Goal prop_case_closed.
Proof. hammer. Qed.
