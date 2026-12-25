(* The translation options, each at its default and flipped, on small
   declarations.  Every Redirect writes the output of one command to
   spec_transl.d/<name>.out and every hammer_dump and Hammer_dump_transl a
   problem to spec_transl.d/ (COQHAMMER_DUMP_DIR); check-spec-transl.sh
   asserts on them.  Every flip is followed by Hammer_cleanup, which empties
   the translation cache. *)

From Hammer Require Import Hammer.
From Corelib Require PrimArray PrimFloat PrimString PrimInt63 Uint63Axioms.
Require Import spec_defs.
Set Warnings "-default-output-directory".
Set Hammer Predictions 16.

Inductive tagged : nat -> Set := tg : forall n, tagged n.
Parameter fb : {n : nat | 0 < n} -> bool.
Fixpoint even (n : nat) : bool := match n with O => true | S k => odd k end
with odd (n : nat) : bool := match n with O => false | S k => even k end.
Inductive app3 : nat -> Set := mk3 : forall n m : nat, app3 (S n + m).
Parameter Q : forall A : Type, A -> Prop.
Axiom q_bool : Q bool true.
Axiom q_empty : forall x : Empty_set, Q _ x.
Axiom q_dec : forall n m : nat, Q _ (PeanoNat.Nat.eq_dec n m).
Inductive codes : Set :=
| Code0 | Code1 | Code2 | Code3 | Code4 | Code5 | Code6 | Code7 | Code8 | Code9.
Inductive mixed : forall b, match b return Type with true => True | _ => nat end
  -> Prop :=
| mixed0 : mixed false 0
| mixed1 : forall p : True, mixed true p -> mixed true p.
Definition refl0 : 0 = 0 := eq_refl.
Inductive J (p : 0 = 0) : Set := jc : J p | jd : nat -> J p.
Inductive at_refl : J refl0 -> Prop := ar : at_refl (jc eq_refl).
Parameter R : Prop.
Parameter r : R.
Inductive tyidx : forall A : Type, A -> nat -> Prop :=
| ti0 : forall A (a : A), tyidx A a 0
| ti1 : forall p : R, tyidx R p 0 -> tyidx R p 1.
Inductive lk (m : nat) : Prop := lk0 : forall n : nat, m < n -> lk m.
Inductive huge : nat -> Prop :=
| huge0 : huge 0
| huge1 : forall n, huge n -> huge (S n)
| huge2 : huge 4000.
Inductive some_pred (P : (nat -> Prop) -> Prop) : Prop :=
  sp : forall Q, P Q -> some_pred P.

Redirect "spec_transl.d/d_vec" Hammer_transl "vec".
Redirect "spec_transl.d/d_ev" Hammer_transl "ev".
Redirect "spec_transl.d/d_tagged" Hammer_transl "tagged".
Redirect "spec_transl.d/d_S" Hammer_transl "S".
Hammer_dump_transl "even" "even.p".
Redirect "spec_transl.d/d_app3" Hammer_transl "app3".
Hammer_dump_transl "q_bool" "q_bool.p".
Hammer_dump_transl "q_empty" "q_empty.p".
Redirect "spec_transl.d/d_q_dec" Hammer_transl "q_dec".
Redirect "spec_transl.d/d_codes" Hammer_transl "codes".
Redirect "spec_transl.d/d_mixed" Hammer_transl "mixed".
Redirect "spec_transl.d/d_lk" Hammer_transl "lk".

Goal forall n (h : ev (S (S n))) (x : fin 0) (g : nat -> nat) k m
    (e : k = S m) (y : fin k), ev n.
Proof.
  intros n h x g k m e y.
  hammer_dump "facts.p".
  Unset Hammer LocalFacts.
  hammer_dump "nofacts.p".
  Set Hammer LocalFacts.
  Unset Hammer AppliedTyping.
  hammer_dump "noapplied.p".
  Set Hammer AppliedTyping.
Abort.

Goal forall t : tyidx R r 1, False.
Proof.
  intros t.
  hammer_dump "tyidx.p".
Abort.

Goal forall n (h : huge (S n)) (g : ev (S (S n))), False.
Proof.
  intros n h g.
  hammer_dump "huge.p".
Abort.

Goal some_pred (@all nat) -> False.
Proof.
  intros h.
  hammer_dump "quantifier.p".
Abort.

Goal forall m (h1 : lk m) (h2 : lk m), False.
Proof.
  intros m h1 h2.
  hammer_dump "repeated.p".
Abort.

Unset Hammer InversionGuardOmission.
Hammer_cleanup.
Redirect "spec_transl.d/guards_ev" Hammer_transl "ev".
Set Hammer InversionGuardOmission.

Set Hammer ClosureGuards.
Hammer_cleanup.
Redirect "spec_transl.d/closure_vec" Hammer_transl "vec".
Unset Hammer ClosureGuards.

Unset Hammer InversionSimplification.
Hammer_cleanup.
Redirect "spec_transl.d/unsimpl_tagged" Hammer_transl "tagged".
Set Hammer InversionSimplification.

Unset Hammer AppliedTyping.
Hammer_cleanup.
Redirect "spec_transl.d/unapplied_S" Hammer_transl "S".
Hammer_dump_transl "fb" "unapplied_fb.p".
Set Hammer AppliedTyping.

Unset Hammer MutualFixpoints.
Hammer_cleanup.
Redirect "spec_transl.d/unmutual_even" Hammer_transl "even".
Set Hammer MutualFixpoints.

Unset Hammer IndexTerms.
Hammer_cleanup.
Redirect "spec_transl.d/unindexed_app3" Hammer_transl "app3".
Set Hammer IndexTerms.

Set Hammer PredicatePatternRules.
Hammer_cleanup.
Redirect "spec_transl.d/rules_at_refl" Hammer_transl "at_refl".
Redirect "spec_transl.d/rules_huge" Hammer_transl "huge".
Goal forall n (h : ev (S (S n))), ev n.
Proof.
  hammer_dump "rules16.p".
  Set Hammer Predictions 128.
  hammer_dump "rules128.p".
  Set Hammer Predictions 16.
Abort.
Unset Hammer PredicatePatternRules.

Set Hammer DataPatternRules.
Hammer_cleanup.
Hammer_dump_transl "vec" "drules_vec.p".
Hammer_dump_transl "fin" "drules_fin.p".
Unset Hammer DataPatternRules.

(* The guard of Lt reaches Lt again through the variable of a let: the
   guard of z is the membership atom of Lt, whose definition is recursive. *)
Inductive Lt : Set := lt0 : Lt
| lt1 : (let T := Lt in exists _ : T, True) -> Lt.
Goal forall z : Lt, z = z.
Proof.
  hammer_dump "lt.p".
Abort.

(* The arity of SJ is a definition outside the known ones. *)
Module Private_K. Definition rel := nat -> nat -> Prop. End Private_K.
Inductive SJ : Private_K.rel :=
| sj : SJ 0 1
| sj2 : forall n m, SJ n m -> SJ (S n) m.
Goal forall n, SJ n 1 -> SJ (S n) 1.
Proof.
  intros n h.
  hammer_dump "sj.p".
Abort.

(* The guard of Grow n meets Grow (S n) in a payload: the typing of gr is
   the membership atom of Grow 0, whose definition states the atom of
   Grow 1. *)
Inductive Grow (n : nat) : Set :=
| grow0 : Grow n
| grow1 : (exists _ : Grow (S n), True) -> Grow n.
Parameter gr : Grow 0.
Hammer_dump_transl "gr" "gr.p".

(* Under ClosureGuards the guard of the proof in the equation of kx_n at kx1
   is its proposition. *)
Inductive Kx : Set := kx0 : Kx | kx1 : forall n : nat, (exists m, m = n) -> Kx.
Definition kx_n (k : Kx) : nat := match k with kx0 => 0 | kx1 n _ => n end.
Set Hammer ClosureGuards.
Hammer_dump_transl "kx_n" "closure_kx_n.p".
Unset Hammer ClosureGuards.
Hammer_cleanup.

(* The guards at an enumeration are the membership atom of its type, whose
   definition, stated once, states its constructors. *)
Parameter fc : codes -> codes -> nat.
Axiom fc_ax : forall x y : codes, fc x y = 0.
Redirect "spec_transl.d/d_fc_ax" Hammer_transl "fc_ax".
Hammer_dump_transl "fc_ax" "fc_ax.p".

(* The membership atom of Wr nat has a definition, which states the one of
   codes its payload mentions. *)
Inductive Wr (A : Type) : Set :=
| wr0 : Wr A
| wr1 : (exists _ : codes, True) -> Wr A.
Parameter wr_nat : Wr nat.
Hammer_cleanup.
Hammer_dump_transl "wr_nat" "wr_nat.p".

(* The definition of the enumeration Hf states the lift of nat -> Hf, which
   states the atom of Hf.  The guard of sc_ax and the definition of Sc, whose
   carrier guard has that lift, are stated the same way whether or not the
   lift was built before. *)
Inductive Hf : Set := hf0 | hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7
| hf8 : (exists _ : nat -> Hf, True) -> Hf.
Parameter hf : Hf.
Inductive Sc : Set := sc : forall h : nat -> Hf, h 0 = hf0 -> Sc.
Axiom sc_ax : forall s : Sc, s = s.
Hammer_dump_transl "sc_ax" "sc_fresh.p".
Hammer_cleanup.
Hammer_dump_transl "hf" "hf.p".
Hammer_dump_transl "sc_ax" "sc_after.p".

(* The let in the predicate of a subset is lifted within the lift of the
   predicate, which is shared: where that lift is built, the guard of sl is
   the membership atom of the subset and q_sl states its definition. *)
Parameter sl : {n : nat | let m := n in 0 < m}.
Axiom q_sl : Q _ sl.
Hammer_cleanup.
Redirect "spec_transl.d/d_sl" Hammer_transl "sl".
Hammer_cleanup.
Redirect "spec_transl.d/d_q_sl" Hammer_transl "q_sl".

(* The let of q_let stands as its symbol in the subset of its body, which
   every conversion of the subset mentions: the subset has its definition. *)
Axiom q_let : let T := nat in forall s : {n : T | 0 < n}, Q _ s.
Redirect "spec_transl.d/d_q_let" Hammer_transl "q_let".

(* The case in the parameter of Wr is on the proof p, so it is lifted apart
   at each occurrence: the instance has no definition. *)
Axiom q_case : forall (b : bool) (p : b = true),
  Q (Wr (match p in _ = c return Set with eq_refl => nat end)) (wr0 _).
Redirect "spec_transl.d/d_q_case" Hammer_transl "q_case".

(* Primitive literals.  An integer, a float or a string is a constant of its type,
   the same at each occurrence, and distinct from the others.  An array is made
   from its default by setting the elements that differ from it.  A primitive
   operation on literals equals its value, while there is room to write it.  So
   does a definition with an argument or a value of a primitive type, unless it
   is stuck or takes too many steps.  One variable may take any literal, and the
   others those with which a term of the axiom is one of the problem.  Other
   functions and predicates are evaluated at the values of the operations. *)
Section Primitive.
  Import PrimArray PrimFloat PrimString PrimInt63 Uint63Axioms.
  Definition arr (n : nat) := [| [| n; 0 | 0 |] | [| | n |] |]%array.
  Parameter lit : int -> float -> string -> Prop.
  Axiom lit_ax : lit 5%uint63 0.5%float "a b"%pstring -> lit 5%uint63 1%float "a b"%pstring.
  Axiom op_ax :
    lit (add (mul 2 3) 1)%uint63 (0.5 + 0.25)%float (cat "a" "b")%pstring ->
    lit (length (make 1000 97))%uint63 (0 - 0)%float "" ->
    lit 0%uint63 (-0)%float "".
  Axiom inst_ax : forall x, ltb x 7%uint63 = true -> fst (diveucl 7 2)%uint63 = x ->
    lit x 1%float "" -> lit x 1%float "c".
  Parameter unknown : int.
  Parameter rel : int -> int -> Prop.
  Axiom rel_ax : (forall x y, ltb x y = true -> rel x y) -> rel 2 3 -> rel 4 5.
  Axiom to_Z_ax : (forall x y, BinNums.IntDef.Z.lt (to_Z x) (to_Z y) -> rel x y) -> rel 2 3.
  Axiom false_ax : (forall x y, BinNums.IntDef.Z.lt (to_Z x) (to_Z y) -> rel x y) ->
    BinNums.IntDef.Z.lt (to_Z 1) (to_Z unknown) -> rel 5 4.
  (* The first case is unknown and the second one holds. *)
  Definition either (x y : int) : Prop := ltb x unknown = true \/ ltb x y = true.
  Axiom either_ax : either 2 3 -> rel 2 3.
  (* Two proofs may be the same, and so may functions. *)
  Definition some (n : nat) : exists m : nat, True := ex_intro _ n I.
  Definition same_proof (x : int) := (if ltb x 5 then some 1 else some 2) = some 2.
  Inductive smark : SProp := smark1 | smark2.
  Record smarked := { sat : int; smark_of : smark }.
  Definition same_smark (x : int) := Build_smarked x smark1 = Build_smarked x smark2.
  #[universes(polymorphic)] Inductive mark@{s;u} : Type@{s;u} := mark1 | mark2.
  Record marked := { at_ : int; mark_of : mark@{SProp;Set} }.
  Definition same_mark (x : int) := Build_marked x mark1 = Build_marked x mark2.
  Definition same_part (x : int) := (if ltb x 5 then @inl False False else inr) = inr.
  Axiom same_ax : same_proof 3 -> same_smark 3 -> same_mark 3 -> same_part 3 -> rel 2 3.
  Definition max := max_length.
  Definition digits (x : int) := cons (add x 1%uint63) nil.
  Definition stuck (x : int) := add x unknown.
  Fixpoint power (n : nat) (x : int) :=
    match n with O => x | S n => add (power n x) (power n x) end.
  Axiom def_ax : digits 4%uint63 = nil -> lit max 1%float "" ->
    lit (stuck 4) 1%float "" -> lit (power 70 4) 1%float "".
  Axiom cat_ax : lit 5%uint63 1%float
    ltac:(let rec chain n s :=
            match n with O => exact s | S ?n => chain n (cat s "ab") end in
          chain 200 ""%pstring).
  Record range := mk_range { lo : int; hi : int; ordered : ltb lo hi = true }.
  Inductive tree := node (x : int) (red : bool) (l r : tree) | leaf.
  Definition root (s : {t : tree | t <> leaf}) :=
    match proj1_sig s with node x _ _ _ => x | leaf => 0%uint63 end.
  Record fine_tree := fine { shape : tree; is_fine : shape = shape }.
  Definition first (n : int) (s t : fine_tree) := s.
  Definition pick (A : Type) (n : int) (p : n = n) (x y : A) := x.
  Parameters f g : int -> int.
  Axiom record_ax : forall x y (H : ltb x y = true),
    hi (mk_range x y H) = add 3 4 -> hi (mk_range 5 6 eq_refl) = 6%uint63.
  Axiom subset_ax : forall H,
    root (exist _ (node 5 true (node (add 3 4) true leaf leaf) leaf) H) = 5%uint63.
  Axiom subset_record_ax :
    first (add 3 4) (fine leaf eq_refl) (fine leaf eq_refl) = fine leaf eq_refl.
  Axiom proof_ax : pick (int -> int) 3 eq_refl f g (add 3 4) = f 7%uint63.
  Record cfg (n : nat) := mk_cfg { width : int; height : int }.
  Record opt (b : bool) := mk_opt { flag : if b then int else {x : int | x = 0%uint63}; size : int }.
  Axiom cfg_ax : width 3 (mk_cfg 3 5 6) = 5%uint63 -> size true (mk_opt true 5%uint63 6) = 6%uint63 ->
    forall n, height n (mk_cfg n 5 6) = 6%uint63.
  Axiom opt_ax : size (ltb 2 1) (mk_opt (ltb 2 1) (exist _ 0%uint63 eq_refl) 6) = 6%uint63 ->
    forall b x, size b (mk_opt b x 6) = 6%uint63.
  (* Proofs are left out only at some parameters, and at a proposition. *)
  Record part (b : bool) := mk_part { body : tree; rest : if b return Type then True else nat }.
  Definition top (b : bool) (p : part b) (n : int) :=
    match body b p with node x _ _ _ => add x n | leaf => n end.
  Inductive box (A : Type) := mk_box (a : A) (x y : int).
  Definition diff (A : Type) (b : box A) := match b with mk_box _ _ x y => sub x y end.
  Parameter on : forall A : Type, A -> Prop.
  Axiom box_ax : (forall A (b : box A), on _ b -> on _ (diff A b)) ->
    on (box nat) (mk_box nat 0 9 5) -> on nat 0.
  Axiom part_ax : (forall b (p : part b), on _ p -> on _ (top b p 3)) ->
    on (part true) (mk_part true leaf I) -> on (part false) (mk_part false leaf 0) ->
    forall (B : Prop) (b : B), (on B b -> lit (diff B (mk_box B b 3 7)) 1%float "") -> on nat 0.
  Axiom neg_ax : (forall b (p : part (negb b)), on _ b -> on _ p -> on _ (top (negb b) p 3)) ->
    on _ false -> on _ (mk_part false leaf 0) -> on nat 0.
  Parameter keyed : Type -> int -> Prop.
  Axiom proof_box_ax : (forall (B : Prop) (b : B) (c : bool) x,
      if c then keyed B x -> on int (diff B (mk_box B b x 7)) else True) ->
    (forall x, keyed nat x -> ltb x 9 = true) -> keyed nat 5 -> on nat 0.
  (* A lemma has no use at a term of the type of a variable of another one. *)
  Fixpoint total (l : list int) := match l with nil => 0%uint63 | cons x l => add x (total l) end.
  Axiom name_ax : (forall l : list int, on _ l -> ltb (total l) 3 = true) /\
    (forall l : list nat, on _ l -> on nat 0) -> on (list nat) nil -> on nat 0.
  (* The terms of the instances grow, but only in proportion to the problem. *)
  Fixpoint size_of (l : list int) := match l with nil => 0%uint63 | cons _ l => add 1 (size_of l) end.
  Parameter ints : list int.
  Axiom grow_ax :
    (forall l : list int, on _ l -> ltb (size_of l) 9 = true -> on _ (app (app l l) (app l l))) ->
    on _ ints -> on nat 0.
  Axiom grow_type_ax :
    (forall A n, keyed A n -> ltb n 9 = true -> keyed (A * A * (A * A)) n) ->
    keyed nat 3 -> keyed nat 4 -> on nat 0.
  Axiom grow_let_ax :
    ltac:(let rec sum n x :=
            match n with
            | O => exact (keyed nat x)
            | S ?n => let y := fresh in refine (let y := add x x in _); sum n y
            end
          in sum 30 (add unknown 1)).
  (* A hypothesis with a use at each term that it gives leaves room for a guess
     in another one. *)
  Goal forall K : int -> Prop, (forall x, K x -> K (add x 1)) -> K 3%uint63 ->
    (forall x, BinNums.IntDef.Z.lt (to_Z 8) (to_Z (mul x x)) -> on nat 0) -> on nat 0.
  Proof. intros K h1 h2 h3. hammer_dump "guess.p". Abort.
End Primitive.
Hammer_dump_transl "arr" "arr.p".
Hammer_dump_transl "lit_ax" "lit_ax.p".
Hammer_dump_transl "op_ax" "op_ax.p".
Hammer_dump_transl "inst_ax" "inst_ax.p".
Hammer_dump_transl "rel_ax" "rel_ax.p".
Hammer_dump_transl "to_Z_ax" "to_Z_ax.p".
Hammer_dump_transl "false_ax" "false_ax.p".
Hammer_dump_transl "either_ax" "either_ax.p".
Hammer_dump_transl "same_ax" "same_ax.p".
Hammer_dump_transl "def_ax" "def_ax.p".
Hammer_dump_transl "cat_ax" "cat_ax.p".
Hammer_dump_transl "record_ax" "record_ax.p".
Hammer_dump_transl "subset_ax" "subset_ax.p".
Hammer_dump_transl "subset_record_ax" "subset_record_ax.p".
Hammer_dump_transl "proof_ax" "proof_ax.p".
Hammer_dump_transl "cfg_ax" "cfg_ax.p".
Hammer_dump_transl "opt_ax" "opt_ax.p".
Hammer_dump_transl "box_ax" "box_ax.p".
Hammer_dump_transl "part_ax" "part_ax.p".
Hammer_dump_transl "neg_ax" "neg_ax.p".
Hammer_dump_transl "proof_box_ax" "proof_box_ax.p".
Hammer_dump_transl "name_ax" "name_ax.p".
Timeout 20 Hammer_dump_transl "grow_ax" "grow_ax.p".
Timeout 20 Hammer_dump_transl "grow_type_ax" "grow_type_ax.p".
Timeout 20 Hammer_dump_transl "grow_let_ax" "grow_let_ax.p".

(* A family whose indices are hidden by a definition of its arity: a match on it
   has its equations. *)
Definition brel (A : Type) := A -> A -> Type.
Inductive star (R : brel nat) : brel nat :=
| star_refl : forall x, star R x x
| star_step : forall x y z, R x y -> star R y z -> star R x z.
Fixpoint len R x y (s : star R x y) : nat :=
  match s with star_refl _ _ => 0 | star_step _ _ _ _ _ s' => S (len _ _ _ s') end.
Redirect "spec_transl.d/d_len" Hammer_transl "len".

(* Existential variables are quantified, with the hypotheses that mention them
   as premises: inside the products that bind the values of their context, as a
   function of the variable whose value differs between the hypothesis and the
   goal, and after the ones in their type.  A value is assumed to exist, but not
   where that depends on another one, as in the last goal. *)
Section Evars.
  Parameter E : nat -> nat -> Prop.
  Parameter pos : forall n, 0 < n -> nat.
  Goal forall n, exists m, E n m -> E m m.
  Proof. intro n. evar (k : nat). exists k. intro h. hammer_dump "evar_hyp.p". Abort.
  Goal forall n, exists m, E n m.
  Proof. intro n. eexists. revert n. hammer_dump "evar_product.p". Abort.
  Goal forall n, exists m, E n m.
  Proof. intro n. eexists. induction n. all: cycle 1. hammer_dump "evar_function.p". Abort.
  Goal exists f : nat -> nat, E (f 0) (f 1).
  Proof. eexists. hammer_dump "evar_own_function.p". Abort.
  Goal exists n (v : vec nat n), E n n /\ v = v.
  Proof. do 2 eexists. hammer_dump "evar_type.p". Abort.
  Goal forall n, exists p : 0 < n, E (pos n p) n.
  Proof. intro n. eexists. hammer_dump "evar_proof.p". revert n.
    match goal with |- forall n, @?G n => cut (exists n, G n); [ admit | eexists ] end.
    hammer_dump "evar_instance.p". Abort.
End Evars.

(* A lemma applying an eliminator to an argument per constructor of a large
   enumeration translates in time that lets the provers run. *)
Timeout 10 Hammer_dump_transl "Corelib.Init.Byte.byte_rect" "byte_rect.p".
