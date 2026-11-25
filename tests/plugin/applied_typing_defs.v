(* The definitions of the positive applied typing canaries of
   applied_typing_canaries.v, which check-consistency.sh compiles with this
   file in its temporary directory. *)

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).
Arguments vnil {A}.
Arguments vcons {A n}.

Fixpoint vapp {A n m} (u : vec A n) (v : vec A m) : vec A (n + m) :=
  match u in vec _ k return vec A (k + m) with
  | vnil => v
  | vcons x t => vcons x (vapp t v)
  end.

Fixpoint vlen {A n} (u : vec A n) : nat :=
  match u with vnil => 0 | vcons _ t => S (vlen t) end.

Lemma vlen_spec : forall A k (w : vec A k), vlen w = k.
Proof. induction w; simpl; congruence. Qed.

Inductive ev : nat -> Prop := ev0 : ev 0 | evSS : forall n, ev n -> ev (S (S n)).
Inductive Good : nat -> Prop := good : forall k, Good (1 + k).
Inductive fin : nat -> Set := F1 : forall n, fin (S n) | FS : forall n, fin n -> fin (S n).
