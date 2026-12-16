(* Coq translation options *)

(* higher debug level implies more logging; 0 - no logging; 5 - highest *)
let opt_debug_level = 0
(* should guards be generated from types of free variables?
   opt_closure_guards = true implies opt_lambda_guards = true *)
let opt_closure_guards = ref false
(* should guards be generated from types of lambda-bound variables? *)
let opt_lambda_guards = false
(* should the generic inversion axiom of an inductive family omit the typing
   guards of its parameters and indices (Coq_transl.inversion_keeps_guard)?
   The axiom without guards does not follow from the one with them, so an
   ATP proof may use it and fail to reconstruct.  Closure guards take
   precedence. *)
let opt_inversion_guard_omission = ref true
(* should every inductive enumeration, subset or empty type that occurs as a
   term get the membership definition [forall fv x. $HasType(x, T) <=>
   G(x, T)], [G] its guard expanded one level?  A small guard at such a type
   is stated by its expansion, and without the definition nothing relates
   it to the atom [$HasType(x, T)] of a polymorphic guard instantiated at
   [T] (Coq_transl.add_membership_bridge). *)
let opt_membership_bridge = ref false
(* should a constant whose type is a product with a target that is not a
   proposition also have its type stated applied, as $_typeof_<c>$applied
   [forall args. guards -> $HasType(c args, R)]
   (Coq_transl.add_typing_axiom)?  Unset, a product type with erasable
   content has the two parts conjoined under $_typeof_<c>. *)
let opt_applied_typing = ref true
(* should the other components of a fixpoint block be named by their own
   constants?  The equations of [c], whose value is [fun xs => fix ... with
   ...] (or [cofix]), then state each other component [j] by the constant
   [s] whose value is the same block at [j], [even(S(x)) = odd(x)], instead
   of a fresh symbol that nothing identifies with [s].  [s] must be in [c]'s
   module under the name of the component's binder, and neither [c] nor [s]
   opaque or a proof.  A problem holding [c] also holds the bundles of its
   named siblings and their structural dependencies. *)
let opt_mutual_fixpoints = ref true
(* should the result indices of a constructor be read with their constructor
   heads exposed and their stuck terms kept as written?  Each index that is
   neither a proposition nor a sort is head-reduced, and so on under the
   constructors exposed; a named fixpoint stays named, so
   [st : stepv (n * m) (S n + m)] has the inverse [i = mul(n,m) & j =
   S(add(n,m))].  An index that exhausts [opt_whnf_budget] or 256 exposed
   nodes, or whose exposure holds a lifted form (an abstraction, a case, a
   fixpoint) that the written index lacks, is read as written.  The
   constructor's own axioms keep its declared type.  Unset, the declared
   result type is evaluated to normal form instead. *)
let opt_index_terms = ref true
(* should the generic inversion axiom of an inductive family solve the
   constructor fields that are bare result indices?  Such a field [n] at an
   informative position is replaced by the index formal [i] of that
   position, with no witness and no equation [i = n]; a field met at a
   second position leaves the equation of the two formals.  By the one-point
   rule [(?[y]: (y = t & F(y))) <=> F(t)] the axiom is equivalent to the
   one with the witnesses and the equations. *)
let opt_inversion_simplification = ref true
(* should a [Prop]-sorted inductive family state its inverse at the patterns
   of the leaves of its cover?  Each leaf whose rule is emitted
   (Spec_rules.emission) gives the axiom [$_inversion_<family>$<n>]: the
   inverse at the leaf's index patterns, as [ev(S(S(k))) => Nat(k) &
   ev(k)], or the negated atom where no constructor survives, as
   [~ev(S(O))]. *)
let opt_predicate_pattern_rules = ref false
(* should a regular data family state its inverse at the patterns of the
   leaves of its cover?  As [opt_predicate_pattern_rules], with each
   surviving constructor stating the equation of the subject [w] with its
   spine: [$HasType(w, vec(A, S(k))) => Nat(k) & ?[x, u]: (... & w =
   vcons(A, k, x, u))]. *)
let opt_data_pattern_rules = ref false
(* should a hypothesis of the goal's context state the inverse of its type at
   its actual indices?  For [h : I p u], [I] a family with a generic
   inverse, the fact [$_hinv_<h>$<I>] (suffixed with the names of the
   context equalities it used) is the disjunction of the constructors of [I]
   that survive at [u], each with its unsolved fields as witnesses and, for
   a data family, the equation of [h] with its spine: [h = F1(n) | ?[y]:
   ($HasType(y, fin(n)) & h = FS(n, y))] for [h : fin (S n)]
   (Coq_transl.add_local_fact). *)
let opt_local_facts = ref true
(* should guards be generated for injectivity axioms? *)
let opt_injectivity_guards = false
(* should guards be generated for discrimination axioms? *)
let opt_discrimination_guards = false
(* should Coq.Init.Logic.eq be translated to FOL equality? *)
(* (currently, setting this to false will result in equality being unusable) *)
let opt_translate_eq = true
(* should the arity of constants be optimized as by Paulson & Meng? *)
let opt_arity_optimization = true
(* should arity of constants be optimized even if constant occurs with different arities? *)
let opt_multiple_arity_optimization = true
(* should a zero-arity version of a constant be always generated? *)
let opt_always_zero_arity = true
(* should inversion axioms be added for non-propositional inductive types? *)
let opt_inversion_axioms = true
(* should inversion axioms be added for inductive predicates? *)
let opt_prop_inversion_axioms = true
(* should simplify input? *)
let opt_simpl = true
(* should add induction principles? *)
let opt_induction_principles = false
(* should arity of type predicates be optimized? *)
(* (never combine this with opt_multiple_arity_optimization) *)
let opt_type_optimization = false
(* should predicates be optimized? *)
let opt_predicate_optimization = true
(* should omit typing axioms for propositions? *)
let opt_omit_prop_typing_axioms = false
(* should omit typing axioms for top-level propositions? *)
let opt_omit_toplevel_prop_typing_axioms = true
(* should the typing predicate $HasType be used? *)
(* (requires either opt_multiple_arity_optimization = true or opt_arity_optimization = false) *)
let opt_hastype = true
(* should the inversion axioms be more precise for non-propositional
   inductive types? *)
let opt_precise_inversion = true
(* should guard types be lifted? *)
let opt_type_lifting = true
(* should translate Set to Type? *)
let opt_set_to_type = true
(* Handle dependent types: erase propositional case analyses and transports,
   expand refinement types shallowly at each occurrence, classify and ford
   indexed families, and prune branches whose constructor result indices
   rigidly clash with the scrutinee's.  Switching this off restores the
   translation as it was before dependent types were handled: inductives with
   indices stay opaque and the eliminations above are left unerased. *)
let opt_dependent_types = true
(* Alongside the propositional equivalence for a transparent Prop-valued
   definition with an atomic body, also emit the term-level definitional
   equation.  The two sides are one object by delta-conversion, but the
   equivalence relates only their truth, so equations over the definition
   occurring in term position -- as the type argument of an erased proof,
   sumbool payloads being the common case -- can never fire without it.  Not
   emitted for premised or WF-marked equations: there the equivalence is a
   theorem under the premises (Fix_eq) rather than a conversion. *)
let opt_prop_def_term_eqs = true
(* Head-reduction step budget when exposing the inductive type of a case
   scrutinee. *)
let opt_whnf_budget = 64
(* The bound of the guard expansion at an enumeration or a subset type: a
   guard whose expansion in place, nested guards included, holds more than
   this many symbols is stated by the membership atom of its instance, with
   the definition of the atom stated once (Coq_transl.guard_leaf).  An
   expanded guard in an antecedent multiplies the clauses of its formula by
   its number of alternatives, where the atom costs one literal, so the
   expansion is worth it only for a handful of alternatives.  It also
   bounds the chain of definitions that ask for the next one
   (Coq_transl.membership_definition). *)
let opt_guard_expansion_budget = 32
(* With Hammer MembershipBridge, the enumeration guards in the leading
   binder prefix of an axiom other than the conjecture are stated by their
   membership atoms when the product of their numbers of alternatives
   exceeds this factor: each expanded one multiplies the clauses of the
   axiom by its number of alternatives, and the definition of the atom
   gives it its meaning (Coq_transl.prefix_formula). *)
let opt_guard_clause_factor = 8

(* The bounds of the cover of a family's index patterns
   (Spec_rules.walk_cover).  A variable is split only below fewer than
   [opt_spec_depth] constructor layers along its index path.  All candidate
   rules of a family, emitted or not, are charged against the factors times
   the size and the clause estimate of its generic inverse.  The walk visits
   at most [opt_spec_cover_work] term nodes. *)
let opt_spec_depth = 2
let opt_spec_family_size_factor = 4
let opt_spec_family_clause_factor = 4
let opt_spec_cover_work = 16384

(* The bounds of the local fact of a hypothesis (Spec_rules.local_fact): a
   full record of a layer holds at most [opt_spec_hyp_survivors]
   constructors; the fact has at most [opt_spec_hyp_layers] layers, at most
   [opt_spec_hyp_size] nodes, and at most [opt_spec_hyp_clause_cap] and
   [opt_spec_hyp_clause_factor] times the generic inverse's estimated
   clauses; building it visits at most [opt_spec_hyp_work] term nodes. *)
let opt_spec_hyp_survivors = 2
let opt_spec_hyp_layers = 8
let opt_spec_hyp_work = 4096
let opt_spec_hyp_size = 4096
let opt_spec_hyp_clause_factor = 4
let opt_spec_hyp_clause_cap = 256

(***************************************************************************************)
(* Debugging *)

let debug n f = if opt_debug_level >= n then f () else ()
let log n str = if opt_debug_level >= n then print_endline str else ()
