(* The probe definitions of the specification-extraction plan: data families
   with non-uniform indices, a dependent pair, and the [ev] predicate.  The
   goal statements below are only type-checked here; spec_replay.v replays
   fixed ATP cores against these declarations.  The axiom names of the cores
   in cores/ are qualified with this module's name, so renaming a declaration
   or the file invalidates them.  The fam/famo declarations of the probe set
   ([T], [g], [go], [fam], [famo], [pfam], [pfamo]), which no test uses, are
   left out: adding them would change the problems the cores were captured
   from. *)

Parameter P : nat -> Prop.

Inductive packet : nat -> Set :=
| pack : forall n, nat -> nat -> P n -> packet n.

Inductive vec (A : Type) : nat -> Type :=
| vnil : vec A 0
| vcons : forall n, A -> vec A n -> vec A (S n).

Inductive fin : nat -> Set :=
| F1 : forall n, fin (S n)
| FS : forall n, fin n -> fin (S n).

Parameter f : nat -> nat -> nat.

Inductive app2 : nat -> Set :=
| mkapp : forall n m, fin n -> fin m -> app2 (n + m).

Inductive appf : nat -> Set :=
| mkappf : forall n m, fin n -> fin m -> appf (f n m).

Definition vhd (A : Type) (n : nat) (v : vec A (S n)) : A :=
  match v in vec _ m return (match m with 0 => unit | S _ => A end) with
  | vnil _ => tt
  | vcons _ _ x _ => x
  end.

Definition vtl (A : Type) (n : nat) (v : vec A (S n)) : vec A n :=
  match v in vec _ m return (match m with 0 => unit | S k => vec A k end) with
  | vnil _ => tt
  | vcons _ _ _ t => t
  end.

Inductive dpair (A : Type) (B : A -> Type) : Type :=
| dp : forall a : A, B a -> dpair A B.

Inductive ev : nat -> Prop :=
| ev0 : ev 0
| evSS : forall n, ev n -> ev (S (S n)).

(* g01 *)
Goal forall n, packet n -> P n.
Abort.

(* g02 *)
Goal forall A (v : vec A 0), v = vnil A.
Abort.

(* g03 *)
Goal forall A n (v : vec A (S n)), exists x t, v = vcons A n x t.
Abort.

(* g04 *)
Goal forall A n (v : vec A (S n)), v = vcons A n (vhd A n v) (vtl A n v).
Abort.

(* g05 *)
Goal forall (x : fin 0), False.
Abort.

(* g06 *)
Goal forall k (h : app2 k), exists n m, k = n + m.
Abort.

(* g07 *)
Goal forall k (h : appf k), exists n m, k = f n m.
Abort.

(* g08 *)
Goal forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y.
Abort.

(* g09 *)
Goal forall A n (v w : vec A (S n)),
    vhd A n v = vhd A n w -> vtl A n v = vtl A n w -> v = w.
Abort.

(* g10 *)
Goal forall A (v : vec A 2), exists x y, v = vcons A 1 x (vcons A 0 y (vnil A)).
Abort.

(* g11 *)
Goal forall (p : dpair nat fin), exists a b, p = dp nat fin a b.
Abort.

(* p01 *)
Goal forall n, ev (S (S n)) -> ev n.
Abort.

(* p02 *)
Goal ev 1 -> False.
Abort.

(* p03 *)
Goal forall n, ev (S (S (S (S n)))) -> ev n.
Abort.
