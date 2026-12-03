(* Coq translation options *)

(* higher debug level implies more logging; 0 - no logging; 5 - highest *)
let opt_debug_level = 0
(* should guards be generated from types of free variables?
   opt_closure_guards = true implies opt_lambda_guards = true *)
let opt_closure_guards = ref false
(* should guards be generated from types of lambda-bound variables? *)
let opt_lambda_guards = false
(* should the generic inversion axiom of an inductive family omit the typing
   guards of its parameters and indices?  The axiom keeps the guard of its
   subject (the family atom, or its expansion at an enumeration or subset
   instance), its propositional premises and its whole consequent.  When the
   guard of the subject is expanded, an index that solves a constructor
   argument of the expansion keeps its guard: the axiom without it would
   derive the guard of that argument of every object.  This is an ATP
   heuristic: the axiom without its guards is not implied by the axiom with
   them, so an ATP proof may rely on it and fail to reconstruct; unsetting
   Hammer InversionGuardOmission restores the guards.  Closure guards and
   lambda guards take precedence. *)
let opt_inversion_guard_omission = ref true
(* should every inductive enumeration, subset or empty type that occurs as a
   term, with no free variable that stands for a type or a type family, get a
   membership bridge?  A guard at such a type is stated by its expansion, so
   without the bridge nothing relates the expansion to the atom
   [$HasType(x, T)] that a polymorphic guard instantiated at [T] produces.  The
   bridge is the axiom [forall fv x. $HasType(x, T) <=> G(x, T)], with [G] the
   expanded guard; it is shared by every declaration that mentions the type
   instance.  A type whose bridge lifts a subterm to a symbol of its own at
   each conversion gets none: [T] or [G] would hold a symbol that no other
   formula mentions.  Unsetting Hammer MembershipBridge emits none.  A bridge
   holds the expansion of the guard at its type, so the switch can change
   the verdict of [opt_guard_expansion_bounds]: [L] of
   [Inductive L := l0 | l1 : inhabited L -> L], whose payload asks for its
   bridge, is on a cycle and regular with the switch set, and an enumeration
   with it unset. *)
let opt_membership_bridge = ref true
(* should a constant whose type is a product with a target that is not a
   proposition also have its type stated applied?  Its typing axiom
   $_typeof_<c> is the membership [$HasType(c, T)] in the lifted type [T],
   and the axiom $_typeof_<c>$applied is the applied form [forall args.
   guards -> $HasType(c args, R)], which has a guard for every argument, a
   premise for every proof argument and the result type [R].  The membership
   and the unfolding axiom of the lifted type imply the applied form; stating
   it saves the ATP the step through the lifted type, which a proof that uses
   the typing of [c args] needs at every application.  A product type with
   erasable content has both parts whatever its target: with the switch set
   they are the same two axioms, and unset, their conjunction under the name
   $_typeof_<c>.  An applied form whose conclusion is a conjunction of its
   own premises, as for the constructor of a subset type, is a tautology and
   is not emitted.
   Unsetting Hammer AppliedTyping emits no $applied axiom. *)
let opt_applied_typing = ref true
(* should the other components of a fixpoint block be named by their own
   constants?  A definition [c] whose value is [fun xs => fix ... with ...]
   at component [k], declared by [Fixpoint ... with ...] (or by
   [CoFixpoint ... with ...], with [cofix]), has its equations
   stated over [c] and, for every other component [j], over the constant [s]
   whose value is the same block at [j]: [even(S(x)) = odd(x)].  Without it,
   each such component is a fresh symbol with equations of its own in [c]'s
   bundle, which nothing identifies with [s].  A component is named only when
   [s] is found in [c]'s module under the name of the component's binder and
   its value is, as the kernel term, the block at [j], and only when neither
   [c] nor [s] is opaque or a proof.  A problem holding [c] also holds the
   bundles of all its named siblings and their structural dependencies.
   Unsetting Hammer MutualFixpoints names every other component by a fresh
   symbol and delivers no sibling. *)
let opt_mutual_fixpoints = ref true
(* should the result indices of a constructor be read with their constructor
   heads exposed and their stuck terms kept as the declaration wrote them?
   The declared type is split as written, and each index at a position that
   is neither a proposition nor a sort is head-reduced: a constructor keeps
   its head and has its arguments read the same way, a variable is the
   index, and anything else is the index as written.  A named fixpoint stays
   named: [st : stepv (n * m) (S n + m)] has the inverse [i = mul(n,m) & j =
   S(add(n,m))].  A let is zeta-reduced and a cast dropped on the way.  Each
   reduction has the fuel [opt_whnf_budget] and an index at most 256 exposed
   nodes; an index that exhausts either, or whose exposure holds a form the
   translation lifts -- an abstraction, a case, a fixpoint -- that the index
   as written lacks, is read as written.  The inversion axioms, the
   classification and its index equations and the case branches read the
   exposed indices; the constructor's own axioms keep its declared type.
   Unsetting Hammer IndexTerms evaluates the declared result type to normal
   form instead. *)
let opt_index_terms = ref true
(* should the generic inversion axiom of an inductive family solve the
   constructor fields that are bare result indices?  A field [n] that a
   constructor's result index is, at an informative position, is solved by
   the index formal [i] of that position: the axiom states [i] in place of
   [n], with no witness for [n] and no equation [i = n], and the guard of
   [n] at [i], so that [pack : forall n, nat -> nat -> P n -> packet n]
   gives [Nat(i) & ?[x]: (Nat(x) & ?[y]: (Nat(y) & (P(i) & X = pack(i,x,y))))]
   under [$HasType(X, packet(i))].  A field met at a second position leaves
   the equation of the two formals, and every other index its equation.
   This is the one-point rule [(?[y]: (y = t & F(y))) <=> F(t)], so the
   axiom is equivalent to the one with the witnesses and the equations, and
   it is the only inversion axiom of the family either way.  Unsetting Hammer
   InversionSimplification states every field as a witness and every index
   by its equation. *)
let opt_inversion_simplification = ref true
(* should a [Prop]-sorted inductive family state its inverse at the patterns
   of the leaves of its cover?  Each leaf whose rule is emitted
   (Spec_rules.emission) gives the axiom [$_inversion_<family>$<n>], [n]
   the ordinal of the leaf, after the generic inverse in the family's
   bundle: the inverse at the leaf's index patterns, as [ev(S(S(k))) =>
   Nat(k) & ev(k)] at the leaf [S(S(k))] of [ev], or the negated atom
   where no constructor survives, as [~ev(S(O))].  With Hammer
   PredicatePatternRules unset no cover of a [Prop]-sorted family is
   computed. *)
let opt_predicate_pattern_rules = ref false
(* should a regular data family state its inverse at the patterns of the
   leaves of its cover?  As for a [Prop]-sorted family under Hammer
   PredicatePatternRules, each leaf whose rule is emitted gives the axiom
   [$_inversion_<family>$<n>] after the generic inverse: the inverse at the
   leaf's index patterns, over the subject [w] of the family atom, each
   surviving constructor stating the equation of [w] with its spine, as
   [$HasType(w, vec(A, S(k))) => Nat(k) & ?[x, u]: (... & w = vcons(A, k,
   x, u))], or the negated atom where no constructor survives, as
   [~$HasType(w, fin(O))].  With Hammer DataPatternRules unset no cover of
   a data family is computed. *)
let opt_data_pattern_rules = ref false
(* should a hypothesis of the goal's context state the inverse of its type at
   its actual indices?  A local assumption [h : I p u] of an inductive
   family [I] that states its generic inverse gets, after its own axiom and
   in its own bundle, the closed fact [$_hinv_<h>$<I>], followed by the
   names of the equalities of the context it consulted: the constructors
   of [I] that survive at [u], matched with the unconditional equalities
   of the context, each with its unsolved fields as witnesses and, for a
   data family, the equation of [h] with its spine, as [h = F1(n) | ?[y]:
   ($HasType(y, fin(n)) & h = FS(n, y))] for [h : fin (S n)], or for
   [h : fin k] next to [e : k = S n] as [$_hinv_h$fin$e], or [$false]
   where none survives (Coq_transl.add_local_fact).  A problem states the
   fact of a proof hypothesis only where no earlier proof hypothesis has
   the same fact (Coq_transl.register_hypotheses).  With Hammer LocalFacts
   unset no hypothesis is read for it. *)
let opt_local_facts = ref false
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
(* Bound the expansion of a guard at an enumeration or a subset type (that
   of an empty type is [False]): an instance whose guard expansion is
   cyclic, or holds more than [opt_guard_expansion_budget] symbols, takes
   the regular representation everywhere -- the typing atom at every guard,
   its constructors in terms, its matches and its structural axioms.  The
   verdict is a function of the instance, of the declarations it reads and
   of the switches Hammer MembershipBridge, ClosureGuards, IndexTerms and
   MutualFixpoints (Coq_erasure.bounded_class): [L] of
   [Inductive L := l0 | l1 : inhabited L -> L] is regular with Hammer
   MembershipBridge set and an enumeration with it unset. *)
let opt_guard_expansion_bounds = true
(* Twice the largest guard expansion among the extraction test fixtures
   (tests/plugin/EXPECTED-extraction.md). *)
let opt_guard_expansion_budget = 2048
(* With [opt_guard_expansion_bounds] and Hammer MembershipBridge, the
   expanded enumeration guards in the leading binder prefix of one axiom --
   the outer binders of a statement other than the conjecture, the argument
   binders of an applied typing -- are stated by their typing atoms when the
   product of their numbers of alternatives exceeds this factor: as
   antecedents, each multiplies the clauses of the axiom by its number of
   alternatives, and the membership bridge of the type gives the atom its
   meaning (Coq_transl.prefix_formula). *)
let opt_guard_clause_factor = 8

(* The bounds of the cover of a family's index patterns
   (Coq_transl.declaration_cover, Spec_rules.walk_cover).  They are no
   Hammer option: the diagnostic command Hammer_spec_limits sets them, by
   the names of [spec_limits], for every cover computed after it in the
   process.  The caches of the declarations keep a family's cover as it was
   computed, so a bound or a switch set between two uses of the cover takes
   effect for that family once those caches are cleared: by Hammer_cleanup,
   or by the translation of a goal, which clears them.  Hammer_cleanup
   leaves the bounds as they are.  A variable is split only
   above [opt_spec_depth] constructor layers along its index path.  The
   candidate rules of a family's leaves are charged against
   [opt_spec_family_size_factor] times the size of its generic inverse and
   [opt_spec_family_clause_factor] times its clause estimate.  The walk
   visits at most [opt_spec_cover_work] term nodes.
   [opt_spec_charge_skipped] is the charging mode: at 1, the conservative
   one, every candidate is charged, also one that no rule is emitted for;
   at 0 only the candidates whose rules the conditions of emission admit
   (Spec_rules.emission). *)
let opt_spec_depth = ref 2
let opt_spec_family_size_factor = ref 4
let opt_spec_family_clause_factor = ref 4
let opt_spec_cover_work = ref 16384
let opt_spec_charge_skipped = ref 1

(* The bounds of the local fact of a hypothesis (Coq_transl.add_local_fact,
   Spec_rules.local_fact), set as those of the cover are, and read by each
   hypothesis translated after they are set.  A full record of a layer of
   the fact holds at most [opt_spec_hyp_survivors] constructors, and the
   fact at most [opt_spec_hyp_layers] layers, its first included, shared
   by the recursive fields of every layer.  The whole fact, every layer of
   it, is within [opt_spec_hyp_size] nodes, and within
   [opt_spec_hyp_clause_factor] times the clause estimate of the generic
   inverse at the parameters of the hypothesis
   (Coq_transl.local_fact_build) and at most [opt_spec_hyp_clause_cap]
   estimated clauses.  Reading the declarations, those of the families of
   the layers included, matching the constructors of every layer and
   reading the typings of the context visit at most [opt_spec_hyp_work]
   term nodes. *)
let opt_spec_hyp_survivors = ref 2
let opt_spec_hyp_layers = ref 8
let opt_spec_hyp_work = ref 4096
let opt_spec_hyp_size = ref 4096
let opt_spec_hyp_clause_factor = ref 4
let opt_spec_hyp_clause_cap = ref 256

(* The bounds above by their names in Hammer_spec_limits, in the order it
   prints them, each with its largest value. *)
let spec_limits = [
  ("depth", (opt_spec_depth, max_int));
  ("family_size_factor", (opt_spec_family_size_factor, max_int));
  ("family_clause_factor", (opt_spec_family_clause_factor, max_int));
  ("cover_work", (opt_spec_cover_work, max_int));
  ("charge_skipped", (opt_spec_charge_skipped, 1));
  ("hyp_survivors", (opt_spec_hyp_survivors, max_int));
  ("hyp_layers", (opt_spec_hyp_layers, max_int));
  ("hyp_work", (opt_spec_hyp_work, max_int));
  ("hyp_size", (opt_spec_hyp_size, max_int));
  ("hyp_clause_factor", (opt_spec_hyp_clause_factor, max_int));
  ("hyp_clause_cap", (opt_spec_hyp_clause_cap, max_int));
]

(***************************************************************************************)
(* Debugging *)

let debug n f = if opt_debug_level >= n then f () else ()
let log n str = if opt_debug_level >= n then print_endline str else ()
