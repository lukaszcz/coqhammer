(* Shallow interpretation of the derived rule schemata.  D is an arbitrary
   first-order domain; predicates need not be typing predicates or strict.
   These lemmas check no particular ATP output and assume no Rocq axioms. *)
From Stdlib Require Import Lists.List.
Import ListNotations.

Section Rules.
  Context {D : Type}.

  Lemma drop_proved_guard (K A G R : Prop) :
    (G -> K -> A -> R) -> (K -> A -> G) -> K -> A -> R.
  Proof. auto. Qed.

  Lemma no_unconditional_drop :
    ~ (forall A G R : Prop, (G -> A -> R) -> A -> R).
  Proof. intro h; exact (h True False False (fun f _ => f) I). Qed.

  Lemma apply_typing_bridge (typed : D -> Prop) (guard : D -> Prop)
      (result : D -> D -> Prop) (c : D) :
    typed c -> (forall f, typed f -> forall x, guard x -> result f x) ->
    forall x, guard x -> result c x.
  Proof. auto. Qed.

  Lemma solved_field (t : D) (branch : D -> Prop) :
    (exists y, y = t /\ branch y) <-> branch t.
  Proof. split; [intros [y [-> h]]; exact h | intro h; exists t; auto]. Qed.

  (* An actual alternatives list, not merely a list of survivors. *)
  Fixpoint alternatives (bs : list Prop) : Prop :=
    match bs with [] => False | b :: tl => b \/ alternatives tl end.

  Lemma eliminate_all bs (result : Prop) :
    Forall (fun b => b -> result) bs -> alternatives bs -> result.
  Proof.
    intro branches; induction branches as [|b bs hb _ ih]; simpl.
    - contradiction.
    - intros [h | h]; [exact (hb h) | exact (ih h)].
  Qed.

  Lemma hoist_conjunct (C : Prop) bs :
    alternatives (map (fun b => C /\ b) bs) -> C /\ alternatives bs.
  Proof.
    induction bs as [|b bs ih]; simpl; [contradiction | ].
    intros [[hc hb] | h]; [auto | destruct (ih h); auto].
  Qed.

  Lemma attach_recursive_fact (B F : D -> Prop) :
    (exists x, B x) -> (forall x, B x -> F x) -> exists x, B x /\ F x.
  Proof. intros [x hx] step; exists x; auto. Qed.

  (* A checked derivation permits a shortcut but cannot strengthen the
     baseline. Instantiate B and additions at any single structure. *)
  Lemma preserve_models (B : Prop) (additions : list Prop) :
    Forall (fun r => B -> r) additions -> (B /\ Forall (fun r => r) additions <-> B).
  Proof.
    intro checked; split; [intros [b _]; exact b | intro b; split; [exact b | ]].
    induction checked; constructor; auto.
  Qed.

  Section Fiber.
    Context (z : D) (s : D -> D) (N E : D -> Prop).
    Hypothesis inv : forall i, N i -> E i ->
      i = z \/ exists n, N n /\ i = s (s n) /\ E n.
    Hypothesis discr : forall x, s x <> z.
    Hypothesis inj : forall x y, s x = s y -> x = y.

    Lemma two_layers k : N (s (s k)) -> E (s (s k)) -> N k /\ E k.
    Proof.
      intros hn he; destruct (inv _ hn he) as [bad | [n [ht [eq hp]]]].
      - exact (False_rect _ (discr _ bad)).
      - apply inj in eq; apply inj in eq; now subst n.
    Qed.

    Lemma empty_fiber : N (s z) -> ~ E (s z).
    Proof.
      intros hn he; destruct (inv _ hn he) as [bad | [n [_ [eq _]]]].
      - exact (discr _ bad).
      - apply inj in eq; exact (discr _ (eq_sym eq)).
    Qed.

    Lemma closed_empty_fiber : N z -> (forall x, N x -> N (s x)) -> ~ E (s z).
    Proof. intros hz hs; exact (empty_fiber (hs _ hz)). Qed.

    (* A retained pattern guard is stated on the pattern's own variable: the
       compound guard follows from it by constructor typing. *)
    Lemma decomposed_guard :
      (forall x, N x -> N (s x)) -> forall k, N k -> E (s (s k)) -> E k.
    Proof. intros hs k hk he; exact (proj2 (two_layers k (hs _ (hs _ hk)) he)). Qed.
  End Fiber.
End Rules.

Print Assumptions preserve_models.
Print Assumptions two_layers.
Print Assumptions closed_empty_fiber.
Print Assumptions decomposed_guard.
