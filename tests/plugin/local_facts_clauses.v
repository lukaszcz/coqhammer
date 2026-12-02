(* The problem of a goal over h : fin (S n) with Hammer LocalFacts set,
   dumped as local-facts-clauses.p: check-local-facts.sh counts the
   clauses E's clausifier makes of the local fact of h.  The problems of
   chains cut off by the bounds, those of local_facts.v (see there for the
   charges), dumped as local-facts-parse-<name>.p, are parsed by E. *)

From Hammer Require Import Hammer.
Require Import spec_defs chain_defs.

Set Hammer Predictions 16.
Set Hammer LocalFacts.
Goal forall n (h : fin (S n)), h = F1 n \/ exists y, h = FS n y.
Proof. intros. hammer_dump "local-facts-clauses.p". Abort.

(* $false at ev 5; tw with its second sibling left at the layer budget *)
Goal forall (h : ev 5), False.
Proof. intros. hammer_dump "local-facts-parse-ev5.p". Abort.
Hammer_spec_limits "hyp_layers" 2.
Goal forall a b (h : tw (S (S a)) (S b)), True.
Proof. intros. hammer_dump "local-facts-parse-tw-layers2.p". Abort.
Hammer_spec_limits "hyp_layers" 8.
(* ev at S (S (S (S n))): no fact, then one layer for the work, the size
   and the clauses of the second *)
Hammer_spec_limits "hyp_work" 49.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "local-facts-parse-ev4-work-root.p". Abort.
Hammer_spec_limits "hyp_work" 71.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "local-facts-parse-ev4-work-2.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_size" 24.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "local-facts-parse-ev4-size-2.p". Abort.
Hammer_spec_limits "hyp_size" 4096.
Hammer_spec_limits "hyp_clause_cap" 2.
Goal forall n (h : ev (S (S (S (S n))))), ev n.
Proof. intros. hammer_dump "local-facts-parse-ev4-cap-2.p". Abort.
Hammer_spec_limits "hyp_clause_cap" 256.
(* evl at nat -> nat: the template of odl dropped for the work and the
   size of its layer *)
Hammer_spec_limits "hyp_work" 175.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "local-facts-parse-evl-work-2.p". Abort.
Hammer_spec_limits "hyp_work" 4096.
Hammer_spec_limits "hyp_size" 98.
Goal forall k (h : evl (nat -> nat) (S (S k))), True.
Proof. intros. hammer_dump "local-facts-parse-evl-size-2.p". Abort.
Hammer_spec_limits "hyp_size" 4096.
