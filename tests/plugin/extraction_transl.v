(* Translation-shape regression harness for extraction-factored translation.
   The Makefile redirects this file's Hammer_transl output to extraction_transl.out,
   and check-extraction-transl.sh performs line-based assertions over the printed
   axioms and checks what the dumped problems at the end of this file state. *)

From Hammer Require Import Hammer.

From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Classes.RelationClasses
  Streams Vectors.Vector Lists.List Strings.String.
From Corelib.ssr Require Import ssrbool.

Require Import extraction_matches extraction_deptypes extraction_indexed.

Open Scope string_scope.

Inductive sflag : SProp := sflag_intro : sflag.
Parameter sprop_consumer : sflag -> nat.
Definition sprop_arg_term (h : sflag) : nat := sprop_consumer h.

Definition spec_pruned (n : nat) (p : n = n) : {m : nat | n = m} :=
  exist _ n eq_refl.

Inductive proof_first_subset (A : Type) (P : A -> Prop) : Type :=
| proof_first_intro (pf : True) (x : A) (px : P x).

Definition proof_first_make (n : nat) : proof_first_subset nat (fun m => n = m) :=
  proof_first_intro nat (fun m => n = m) I n eq_refl.

Module ShadowTransport.
Definition eq_rect (a b c d e : nat) : nat := e.
End ShadowTransport.

Definition shadow_eq_rect_user (a b c d e : nat) :=
  ShadowTransport.eq_rect a b c d e.

Module ShadowProofNames.
Definition False_rect (A : Type) (p : nat) : nat := p.
Definition eq_refl (A : Type) (x : A) : nat := 3.
Definition eq_trans (A : Type) (x y z : A) (p q : nat) : nat := p.
Definition eq_sym (A : Type) (x y : A) (p : nat) : nat := p.
Definition JMeq_refl (A : Type) (x : A) : nat := 5.
End ShadowProofNames.

Definition shadow_false_rect_user (p : nat) : nat :=
  ShadowProofNames.False_rect {m : nat | p = m} p.
Definition shadow_eq_refl_user : nat := ShadowProofNames.eq_refl nat 0.
Definition shadow_eq_trans_user : nat := ShadowProofNames.eq_trans nat 0 1 2 11 12.
Definition shadow_eq_sym_user : nat := ShadowProofNames.eq_sym nat 0 1 13.
Definition shadow_jmeq_refl_user : nat := ShadowProofNames.JMeq_refl nat 0.

Inductive onebox (A : Type) : Type :=
| onebox_intro (a : A).

Definition box_arg_collision (A : Type) (a : A) (b : onebox A) : A :=
  match b with
  | onebox_intro _ a => a
  end.

Inductive depbox (A : Type) (F : A -> Type) : Type :=
| depbox_intro (x : A) (pf : F x).

Definition depbox_project (P : nat -> Prop) (b : depbox nat P) : nat :=
  match b with
  | depbox_intro _ _ x _ => x
  end.

(* The two apparent refinement carriers form a cycle through their mutual
   declarations.  They must stay regular rather than recursively expanding
   each other's guards forever. *)
Inductive mutual_ref_a : Type :=
| mutual_ref_a_intro (b : mutual_ref_b) (pf : True)
with mutual_ref_b : Type :=
| mutual_ref_b_intro (a : mutual_ref_a) (pf : True).

Definition mutual_ref_identity (a : mutual_ref_a) : mutual_ref_a := a.

(* The formal [A] field looks informative, but [A] can be instantiated by a
   proposition.  Its declaration-level structural axioms therefore cannot be
   skipped based on the formal instance. *)
Inductive poly_ref (A : Type) : Type :=
| poly_ref_intro (x : A) (pf : True).

Goal True.
  Hammer_dump "hammer_dump_smoke.p".
  exact I.
Qed.

(* SProp regression: the sflag argument must be treated like a proof. *)
Hammer_transl "sprop_arg_term".

(* Prop-premise regression: the proof premise must not become an applied term
   argument in the $_typeof_ axiom. *)
Hammer_transl "spec_pruned".

(* Prop binders before a subset carrier are pruned from typing guards, but the
   following carrier still has to be erased at the constructor occurrence. *)
Hammer_transl "proof_first_make".

(* Same-basename user constants must not be treated as canonical proof/transport
   constants. *)
Hammer_transl "ShadowTransport.eq_rect".
Hammer_transl "shadow_eq_rect_user".
Hammer_transl "ShadowProofNames.False_rect".
Hammer_transl "shadow_false_rect_user".
Hammer_transl "shadow_eq_refl_user".
Hammer_transl "shadow_eq_trans_user".
Hammer_transl "shadow_eq_sym_user".
Hammer_transl "shadow_jmeq_refl_user".

(* Split-case constructor binders must not capture same-named function binders. *)
Hammer_transl "box_arg_collision".

(* Instance-dependent user inductives must be classified from actual parameters,
   not from a declaration-level cache entry produced for formal parameters. *)
Hammer_transl "depbox_project".

(* Recursive carrier cycles fall back, and parameter-dependent declarations
   retain their structural axioms. *)
Hammer_transl "mutual_ref_identity".
Hammer_transl "poly_ref".

(* Corpus constants from extraction_matches.v. *)
Hammer_transl "myadd".
Hammer_transl "g".
Hammer_transl "k".
Hammer_transl "even".
Hammer_transl "odd".

(* Corpus constants from extraction_deptypes.v. *)
Hammer_transl "h".
Hammer_transl "safe_pred".
Hammer_transl "tr".
Hammer_transl "proj1_sig".
Hammer_transl "pval".
Hammer_transl "beq".
Hammer_transl "between".
Hammer_transl "tag".
Hammer_transl "extraction_deptypes.vhead".
Hammer_transl "idiv".
Hammer_transl "idiv2".
Hammer_transl "idiv3".

(* Fording makes split equations independent of index guards read from the
   scrutinee's declared type.  This includes type-level function and fixpoint
   wrappers that are only convertible to the matched family. *)
Hammer_transl "dsize".
Hammer_transl "dheight".
Hammer_transl "dstack_size".
Hammer_transl "fstack_value".

(* The nested indexed match also exercises rigid-clash pruning: only its leaf
   branch is possible at index zero. *)
Hammer_transl "dnested".

(* Pruning normalizes the compared indices under a budget: [dcomputed] reaches
   a successor and loses its leaf branch, while [dcomputed_deep] exhausts the
   budget and keeps both. *)
Hammer_transl "dcomputed".
Hammer_transl "dcomputed_deep".

(* Indexed-family fixtures.  Commands in an imported .vo are not replayed, so
   invoke them here to put their emissions under the shape-assertion harness. *)
Hammer_transl "breflect".
Hammer_transl "tagged".
Hammer_transl "untag".
Hammer_transl "ibounded".
Hammer_transl "ibval".
Hammer_transl "ibidx".
Hammer_transl "ibpart".
Hammer_transl "istack_index".
Hammer_transl "istack_index_deep".
Hammer_transl "indexed_poly_subset".
Hammer_transl "indexed_poly_value".
Hammer_transl "okp".
Hammer_transl "fromok".
Hammer_transl "isT".
Hammer_transl "fromisT".
Hammer_transl "istrue".
Hammer_transl "fromtrue".
Hammer_transl "cast".
Hammer_transl "vec".
Hammer_transl "extraction_indexed.vhead".
Hammer_transl "dheight2".
Hammer_transl "jmeq_match".

(* Stdlib regression list. Keep these as structural snapshots, not golden files;
   they pin representative fallback and coverage cases while remaining robust
   across Rocq point releases. *)
Hammer_transl "Nat.add".
Hammer_transl "app".              (* List.app *)
Hammer_transl "Forall".           (* List.Forall *)
Hammer_transl "eq_rect".
Hammer_transl "eq_ind".
Hammer_transl "eq_ind_r".
Hammer_transl "proj1".
Hammer_transl "Acc_rect".
Hammer_transl "Nat.eq_dec".
Hammer_transl "Nat.eqb_spec".
Hammer_transl "sumbool".
Hammer_transl "reflect".
Hammer_transl "introT".
Hammer_transl "sig".
Hammer_transl "prod".
Hammer_transl "Vector.hd".
Hammer_transl "Streams.hd".
Hammer_transl "Equivalence_Reflexive". (* typeclass method projection *)

(* The erasure classification memo is keyed on the occurrence -- the inductive,
   its actual parameters and the context slice they are typed in -- while the
   type of a parameter that is a local hypothesis lives in Defhash, which the
   key does not record.  A hypothesis reaches the translation as a constant, so
   both goals below produce the same key and must not share a verdict: at
   [nat -> Set] the two constructor fields are informative and the occurrence
   keeps its plain typing atom, at [nat -> Prop] the second field is a payload
   and the membership definition of the occurrence is the carrier's type
   conjoined with it.  The
   [hammer_transl] tactic re-translates through [remove_def] and [reinit]
   rather than [cleanup], which is exactly the lifecycle the memo has to
   follow. *)
Inductive memo_ref (A : Type) (P : A -> Type) : Type :=
| memo_ref_intro (x : A) (px : P x).

Goal forall Hp : nat -> Set, forall r : memo_ref nat Hp, True.
Proof.
  intros Hp.
  hammer_transl.
Abort.

Goal forall Hp : nat -> Prop, forall r : memo_ref nat Hp, True.
Proof.
  intros Hp.
  hammer_transl.
Abort.

(* The axioms of each declaration above as a TPTP problem, NAME.p in the
   directory check-extraction-transl.sh reads as $dump_dir, for its checks of
   what they state.  Dumped last, so that the printed axioms above stay those
   of a translation that dumped nothing. *)
Hammer_dump_transl "sprop_arg_term" "sprop_arg_term.p".
Hammer_dump_transl "spec_pruned" "spec_pruned.p".
Hammer_dump_transl "proof_first_make" "proof_first_make.p".
Hammer_dump_transl "ShadowTransport.eq_rect" "ShadowTransport.eq_rect.p".
Hammer_dump_transl "shadow_eq_rect_user" "shadow_eq_rect_user.p".
Hammer_dump_transl "ShadowProofNames.False_rect" "ShadowProofNames.False_rect.p".
Hammer_dump_transl "shadow_false_rect_user" "shadow_false_rect_user.p".
Hammer_dump_transl "shadow_eq_refl_user" "shadow_eq_refl_user.p".
Hammer_dump_transl "shadow_eq_trans_user" "shadow_eq_trans_user.p".
Hammer_dump_transl "shadow_eq_sym_user" "shadow_eq_sym_user.p".
Hammer_dump_transl "shadow_jmeq_refl_user" "shadow_jmeq_refl_user.p".
Hammer_dump_transl "box_arg_collision" "box_arg_collision.p".
Hammer_dump_transl "depbox_project" "depbox_project.p".
Hammer_dump_transl "mutual_ref_identity" "mutual_ref_identity.p".
Hammer_dump_transl "poly_ref" "poly_ref.p".
Hammer_dump_transl "myadd" "myadd.p".
Hammer_dump_transl "g" "g.p".
Hammer_dump_transl "k" "k.p".
Hammer_dump_transl "even" "even.p".
Hammer_dump_transl "odd" "odd.p".
Hammer_dump_transl "h" "h.p".
Hammer_dump_transl "safe_pred" "safe_pred.p".
Hammer_dump_transl "tr" "tr.p".
Hammer_dump_transl "proj1_sig" "proj1_sig.p".
Hammer_dump_transl "pval" "pval.p".
Hammer_dump_transl "beq" "beq.p".
Hammer_dump_transl "between" "between.p".
Hammer_dump_transl "tag" "tag.p".
Hammer_dump_transl "extraction_deptypes.vhead" "extraction_deptypes.vhead.p".
Hammer_dump_transl "idiv" "idiv.p".
Hammer_dump_transl "idiv2" "idiv2.p".
Hammer_dump_transl "idiv3" "idiv3.p".
Hammer_dump_transl "dsize" "dsize.p".
Hammer_dump_transl "dheight" "dheight.p".
Hammer_dump_transl "dstack_size" "dstack_size.p".
Hammer_dump_transl "fstack_value" "fstack_value.p".
Hammer_dump_transl "dnested" "dnested.p".
Hammer_dump_transl "dcomputed" "dcomputed.p".
Hammer_dump_transl "dcomputed_deep" "dcomputed_deep.p".
Hammer_dump_transl "breflect" "breflect.p".
Hammer_dump_transl "tagged" "tagged.p".
Hammer_dump_transl "untag" "untag.p".
Hammer_dump_transl "ibounded" "ibounded.p".
Hammer_dump_transl "ibval" "ibval.p".
Hammer_dump_transl "ibidx" "ibidx.p".
Hammer_dump_transl "ibpart" "ibpart.p".
Hammer_dump_transl "istack_index" "istack_index.p".
Hammer_dump_transl "istack_index_deep" "istack_index_deep.p".
Hammer_dump_transl "indexed_poly_subset" "indexed_poly_subset.p".
Hammer_dump_transl "indexed_poly_value" "indexed_poly_value.p".
Hammer_dump_transl "okp" "okp.p".
Hammer_dump_transl "fromok" "fromok.p".
Hammer_dump_transl "isT" "isT.p".
Hammer_dump_transl "fromisT" "fromisT.p".
Hammer_dump_transl "istrue" "istrue.p".
Hammer_dump_transl "fromtrue" "fromtrue.p".
Hammer_dump_transl "cast" "cast.p".
Hammer_dump_transl "vec" "vec.p".
Hammer_dump_transl "extraction_indexed.vhead" "extraction_indexed.vhead.p".
Hammer_dump_transl "dheight2" "dheight2.p".
Hammer_dump_transl "jmeq_match" "jmeq_match.p".
Hammer_dump_transl "Nat.add" "Nat.add.p".
Hammer_dump_transl "app" "app.p".
Hammer_dump_transl "Forall" "Forall.p".
Hammer_dump_transl "eq_rect" "eq_rect.p".
Hammer_dump_transl "eq_ind" "eq_ind.p".
Hammer_dump_transl "eq_ind_r" "eq_ind_r.p".
Hammer_dump_transl "proj1" "proj1.p".
Hammer_dump_transl "Acc_rect" "Acc_rect.p".
Hammer_dump_transl "Nat.eq_dec" "Nat.eq_dec.p".
Hammer_dump_transl "Nat.eqb_spec" "Nat.eqb_spec.p".
Hammer_dump_transl "sumbool" "sumbool.p".
Hammer_dump_transl "reflect" "reflect.p".
Hammer_dump_transl "introT" "introT.p".
Hammer_dump_transl "sig" "sig.p".
Hammer_dump_transl "prod" "prod.p".
Hammer_dump_transl "Vector.hd" "Vector.hd.p".
Hammer_dump_transl "Streams.hd" "Streams.hd.p".
Hammer_dump_transl "Equivalence_Reflexive" "Equivalence_Reflexive.p".
