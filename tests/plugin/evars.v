From Hammer Require Import Hammer.

Set Hammer SAutoLimit 0.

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
