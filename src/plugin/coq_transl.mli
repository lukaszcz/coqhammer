(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

(* The name of the declaration of the goal, the conjecture of a problem.  Its
   statement keeps the expanded guards of its binders, which the negated
   conjecture asserts, whatever the product of their alternatives. *)
val conjecture_name : string
val reinit : hhdef list -> unit

(* [register_hypotheses names] registers the hypotheses of the goal's
   context, in the order of the context, outermost first, whose
   translations may state local facts (Hammer LocalFacts): a local
   assumption [h : I p u] of an inductive family, decided on its type
   alone, gets after its own axiom, in its own bundle, the axiom
   [$_hinv_<h>$<I>$<e1>...$<en>] (Atp_names.hinv_name), a closed formula
   with no antecedent: the alternatives of the constructors that survive
   at [u], or the conjuncts they all state (Spec_rules.local_fact), with
   the layers of its chain.  Below the one survivor of a layer, each of its
   recursive fields of a family of the mutual block of [I] at [p], whose
   indices descend from those of the layer, both at their unfolding by the
   equalities below (Spec_rules.local_fact), has a layer of its own: the
   constructors of its family matched at those indices, breadth-first, the
   fields in the order of their telescopes, at most [opt_spec_hyp_layers]
   layers, the first included.  A layer where nothing survives makes the
   fact [$false], and one of two survivors or of common conjuncts ends its
   branch of the chain.  The template of another family of the block is
   built at [p] where a field of that family is first offered a layer, at
   most once for the hypothesis.  The bounds of [Coq_transl_opts] are
   those of the whole fact, every layer of it: the first layer that is not
   affordable stops the chain, and the fact is the one with the layers
   before it.  The constructors of every layer are matched with the
   unconditional equalities of the context as the local equalities
   (Spec_rules.match_indices): every local assumption [e : s = t] of Leibniz
   equality, read where the translation states it as the equation of [s] and
   [t] (Coq_convert.equality_carrier), whose carrier, as written, is a
   saturated application of a data inductive, one outside [Prop] and [SProp];
   an equality under a binder or a connective, at a function type, at a sort,
   at a proposition or at a type variable, one stated through a definition of
   [eq] or as any other relation, and a local definition, are none.  The
   equalities are collected once for the registered hypotheses, at the first
   hypothesis whose type is admitted, and each hypothesis reads their sides
   in its own trial, as written: a side is compared with a target by its
   translated term, so a side that is only convertible to a target is another
   term, and a local definition on a side is not unfolded, where in an index
   it is read through its value as far as that exposes a constructor
   (Coq_erasure.read_occurrence).  An equality acts in two ways: where a
   stuck target meets a constructor, an equality between that term and a
   constructor replaces it by the constructor, the first such equality for
   the term and none that leads back to it; and where two constructors
   meet whose parameters differ, an equality between two of their
   parameters identifies them.  So an equality between two variables or
   two stuck terms replaces nothing, and can only identify parameters.
   [e1 ... en] are the equalities that the trials of the constructors of
   the layers of the fact consulted, those that clash included, sorted and
   each once, as Spec_rules.local_fact collects them
   (Spec_rules.consulted_equalities).  The fact follows from the
   axiom of [h], the generic inverses of the families of its layers,
   injectivity, discrimination, the typing axioms and the axioms of
   [e1 ... en].  The work of a hypothesis, bounded by [opt_spec_hyp_work]
   and charged before it is done, counts the equalities twice: the two sides
   of every equality of the context, once, with the declarations it reads
   before a template is started, for reading and preparing them
   (Spec_rules.prepare_local_equalities); and in the match of each
   constructor of every layer, with the declarations of another family of
   the block charged before its template is built, the targets at their
   unfolding by the replacements, each stuck term that has a replacement
   counted as its constructor, recursively (Spec_rules.visit_work, which
   counts each target with Spec_rules.unfolded_size).  So an equality that
   no target reaches costs a hypothesis its reading alone, and a hypothesis
   whose unfolded targets exceed the bound has no fact.  A name is admitted
   only where [reinit] gave it the hypothesis's definition, one with no
   body: a hypothesis is added before the premises, the first definition of
   a name is kept, and the name of a global is qualified, so no global
   takes the place of a hypothesis; a section variable is the hypothesis
   it names.  The registered hypotheses are those of the problem being
   translated: they are cleared with the population of [Defhash], by
   [reinit], which establishes it, and by [cleanup], which drops it, and
   [register_hypotheses] only adds [names] to them, after those it holds
   and in their order, so a caller registers right after [reinit].  A name
   translated after a [reinit] with no
   registration, such as a section variable that a diagnostic translates,
   states no local fact.

   The template of a hypothesis is built on trial and kept only with a fact.
   The templates of the other families of the block are built one after
   another, each registering its lifts while the trial runs, so a template
   built later may be linked to a lift of one built before it; they are
   kept as a prefix of that order: every one up to the last that a layer of
   the fact is matched at, those whose layers attach nothing included, and
   none built after it, so that every lift a kept template may be linked to
   is kept with it.  A fact keeps the whole of each template: the axioms of
   the translation of every branch, those of the constructors that the fact
   eliminates included, such as the typing of an arrow type that only the
   field of an eliminated constructor has.  They are definitional, as those
   of the generic inverse are.  So a problem with Hammer LocalFacts set
   differs from the problem with it unset by the facts and the axioms of the
   templates committed with them, which are translations of the parameters
   and the indices of the hypothesis and of the constructors of the
   families of the templates kept, as the generic inverses of those
   families at those parameters would state them, and in the numbers of the
   symbols minted after a template, the link axioms included.  A template
   discarded adds no axiom and leaves nothing that a later translation
   reads but the fresh identifiers it consumed and the verdicts of the
   erasure it memoized, which a later translation would compute alike: the
   lifts it registered are unregistered, the entries it added to the
   caches of the translation are removed, and so are the structural
   dependencies it recorded for lift symbols, those it recorded for the
   shared symbol [$_arrow] of the arrow types included
   ([Hashing.tentative_lifts]), and the proof-case ordinals it consumed
   are given back, as are those of the trial translation of the typing
   axiom of a hypothesis among the solutions, which is always discarded.
   What it leaves besides is keyed by the symbols it minted, which no
   later translation meets, as the definitions of its [$_let_] symbols
   are, or changes nothing that a translation reads: the lines of the
   decision log, and the counters, which a translation reads, if at all,
   only as differences over what it builds.  A later translation that
   meets the term of one of its lifts mints the lift again, registers it,
   and links it as the translation with the switch unset does, and no link
   names a lift of the discarded template.

   A problem states the local fact of a proof hypothesis, one whose type is
   a proposition, only where no proof hypothesis earlier in the order of
   registration has a fact equal to it up to the names of its bound
   variables (Hashing.canonical), whatever its family and its name: the
   facts of proof hypotheses of one type, or of two types that the
   equalities make the same, are stated once, by the outermost.  The fact
   of a data hypothesis names the hypothesis and is always stated.  Only
   the fact axiom is left out of the problem and of its provenance
   ([problem_provenance]), not out of the bundle of the hypothesis, and
   the axioms of the template committed with it stay.  It is decided on
   the problem, whatever the order of the translations, the caches and the
   premises, and leaves no line in the decision log, which a problem
   composed twice, for itself and for its provenance, would repeat. *)
val register_hypotheses : string list -> unit

(* The decision on the local fact of a registered hypothesis that Hammer
   LocalFacts reads, the fields of its line in the decision log: the
   family of its type, where its type is admitted; the record of the first
   layer of its chain, "full", "common" or "none"; the reason, empty for a
   full fact whose chain no bound stopped; for a fact, the fact and the
   number of layers of its chain; and the local equalities that the trials
   of its layers consulted, by the names of their hypotheses, sorted. *)
type local_fact_decision = {
  hd_family : string option;
  hd_record : string;
  hd_reason : string;
  hd_fact : (Coqterms.coqterm * int) option;
  hd_equalities : string list;
}

(* The decision of the last translation of the registered hypothesis
   [name], [None] where none was made since the hypotheses were last
   registered anew ([reinit], [cleanup]). *)
val local_fact_decision : string -> local_fact_decision option
val translate : string (* name *) -> fol_axioms (* axioms *)

(* [as_translation name make] is [make ()] run as [translate name] runs the
   translation of the declaration [name]: what it delivers, the ownership of
   lifts and the structural dependencies, goes to [name], and a lift owned
   by [name] may be reused at an instance of its term. *)
val as_translation : string -> (unit -> 'a) -> 'a
val retranslate : string list (* names *) -> unit
val get_axioms : string list (* definition names *) -> fol_axioms
val remove_def : string (* name *) -> unit
val cleanup : unit -> unit

(* [begin_problem defs hyps] begins the translation state of a problem
   whose declarations are [defs] and whose goal has the hypotheses named
   [hyps], innermost first, as [Hammer_main] gives them: everything of an
   earlier translation cleared ([cleanup]), then [reinit_problem]. *)
val begin_problem : hhdef list -> string list -> unit

(* [reinit_problem defs hyps] adds the declarations [defs] ([reinit]) and
   registers the hypotheses named [hyps], given innermost first, in the
   order of the context, outermost first ([register_hypotheses]), keeping
   the caches that [reinit] keeps.  [Hammer_transl] begins its translation
   so, after removing the goal and the hypotheses ([remove_def]) instead of
   clearing everything, so that its caches persist across calls. *)
val reinit_problem : hhdef list -> string list -> unit
val speculation_stats : unit -> int * int
(* [fixpoint_siblings c] are the constants defined as the other components
   of the fixpoint block that the raw value of [c] is, by component, [None]
   at the component of [c] and at a component that no constant is defined
   as; [[]] where the value of [c] is no block of at least two components.
   It does not read Hammer MutualFixpoints. *)
val fixpoint_siblings : string -> string option list

(* [fixpoint_block_counts siblings] are the numbers of the components of
   the block whose answer of [fixpoint_siblings] is [siblings], a block of
   at least two components: all of them, those that are constants, the
   definition asked about included, and the others.  The translation of a
   definition whose value is such a block writes them to the decision log,
   on the line [mutual_block<TAB><definition><TAB>components=<n><TAB>
   with=<c><TAB>without=<o>], once for each of its translations and
   whatever the setting of Hammer MutualFixpoints. *)
val fixpoint_block_counts : string option list -> int * int * int

(* The siblings that [Coq_erasure.read_constructor] binds the other
   components of a fixpoint block to: those the translation names the
   components by with Hammer MutualFixpoints set, none with it unset. *)
val index_siblings : Coq_erasure.fixpoint_siblings

(* A translation: its value, with the function that prepends the axioms it
   adds to a list of axioms. *)
type 'a axioms_monad = 'a * (fol_axioms -> fol_axioms)

(* [pat_of ctx ~varying ~vars t] is the pattern of the term [t] of [ctx],
   with the variables [vars] as pattern variables, and the axioms of its
   translation.  [t] is translated once, as a term ([convert_term]: what an
   equation of the inverse translates it by), and the pattern is read off
   the typed term and its translation together.  A variable of [vars] is a
   [PVar].  A saturated application of a constructor is a [PCtor] when
   [Coq_erasure.constructor_argument_mask] answers for it, with [varying]
   the variables of [ctx] at whose instances the pattern is to hold, and
   its translation is the constructor applied to the translations of the
   arguments that are not proofs after erasure, as [convert_unbridged]
   translates an application; its parameters are their translations, its
   proof fields are skipped and its informative fields are read in turn.
   An application with a proof argument that its translation keeps, a
   constant or a lemma application, which the translation does not convert
   to [$Proof], is not such a translation.  Anything else is a [PStuck] of
   its translation.  [Spec_rules.term_of_pat] of the pattern is the
   translation of [t]; a pattern that is not raises
   [Hammer_errors.HammerError]. *)
val pat_of :
  coqcontext -> varying:string list -> vars:string list -> coqterm ->
  Spec_rules.pat axioms_monad

(* [inverse_template ctx indname params] is the template of the inverse of
   the family [indname] at the parameters [params] of [ctx], with no
   [tm_params], and the axioms of its translation.  It is [None] where no
   inverse is emitted: when a constructor of [indname] is missing from the
   declarations, or when [indname] is a data family that is a subset at the
   declaration ([Coq_erasure.classify_decl]).  Any other family has one, an
   enumeration or a family with no constructor included; the latter has no
   branch.  [eq] has one too, though it has no inverse.  Two shapes get a
   template where the generic inverse states less: a family with no
   constructor, which has no inverse, and a [Prop]-sorted family with no
   parameter and no index that has a constructor, whose inverse is [$True]
   under the outer part, with no constructor read.  For these two shapes the
   template translates, and so may draw identifiers and mint lifts, where
   the inverse does not, so the generic inverse decides these two shapes
   from the arity and the list of constructors, before anything is
   translated: for the first it builds nothing, and for the second only the
   outer part.

   The outer part is what the family's inverse ([add_inversion_axioms])
   states of its variables, the formals and the subject [X<id>], under the
   current settings, and nothing else is translated for it.  Without Hammer
   ClosureGuards: a formal that is a proof is a [Proof] premise and is
   substituted by its proof casts in what follows; an informative one has
   the guard the inverse states, none where Hammer InversionGuardOmission
   omits it; the subject has its guard at the family, for a data family, or
   is the family's proposition, the premise of a [Prop]-sorted one.  With
   it, every variable is bound with its guard and nothing is substituted.
   [tm_atom] is what is stated of the subject.  The index formals of the
   arity are instantiated at [params].

   Each branch walks its constructor's fields at [params] in telescope order
   as an existential of the inverse is translated: a field whose type
   [Coq_typing.check_prop] decides is a proposition, in the context of the
   formals, the subject and the earlier informative fields, is a [Payload] of
   its translated proposition and is substituted by its proof cast in what
   follows; any other field is a [Field] with its guard in the extended
   context.  The index patterns are the exposed result indices
   ([Coq_erasure.read_constructor]) at the informative index positions, read
   by [pat_of] with the informative fields as [vars].  [br_spine] is the
   translation of the constructor applied to the parameters and the fields.
   [br_recursive] is read off the translated guards and payloads, with the
   earlier informative fields as [vars], against the types of the fields
   and the parameters [params] ([Spec_rules.recursive_entry]).

   The fresh identifiers are drawn in this order: the arity telescope and
   the subject's name, then the reading of every constructor, then the proof
   casts, then the translations: the premises and guards of the outer part
   in the order of the variables, the subject's last, and the branches in
   constructor order, in each the fields in order, then the index patterns
   from the last position to the first, then the spine.
   [Coq_typing.check_prop], asked of the variables and of the fields, draws
   identifiers on a type with a [let] whose body binds a variable, since it
   substitutes the [let] with [dsubst], which renames every binder it meets,
   and where evaluating the type reads back a substitution into a term that
   binds a variable. *)
val inverse_template :
  coqcontext -> string -> coqterm list ->
  Spec_rules.template option axioms_monad

(* [declaration_template indname] is the template of the inverse of
   [indname] at its own parameters, which are the formals of [tm_params],
   with their guards, as [inverse_template] builds it in the empty context,
   drawing its identifiers in the same order.  It is built once for the
   population of the declarations and kept with the caches of the
   declarations.  The first use is the template as built; a later one is the
   template under [Spec_rules.refresh_template], so that no two formulas
   share a binder name.  The generic inverse [$_inversion_<indname>] is
   assembled from the template as built where no use of it precedes the
   inverse since the caches of the declarations were last cleared, and
   otherwise from a refreshed one, with its axioms delivered again; the
   identifiers the inverse drew for its own build, the arity telescope and
   the subject's name [X<id>], then go unused.  Every use adds the axioms
   of the translation and delivers its structural dependencies and the
   ownership of its lifts to what is being translated, as a cached lift
   does. *)
val declaration_template : string -> Spec_rules.template option axioms_monad

(* [weaker_guard_count tm] counts the fields of the branches of the template
   [tm] of a declaration whose guard the simplified inverse states at a
   solved field and that a computation at the solution might strengthen
   ([Spec_rules.weaker_guards]): the fields whose type is a function applied
   to arguments that mention a field solved by matching the branch at the
   informative index formals, and whose guard holds, anywhere in it, a
   typing atom whose type argument mentions that field ([br_computed]).  The
   count is that of the matches of Hammer InversionSimplification, whatever
   its setting. *)
val weaker_guard_count : Spec_rules.template -> int

(* [generic_inverse indname tm] is the formula of the generic inverse
   [$_inversion_<indname>] that the translation states under the current
   settings, assembled from the template [tm] of the declaration [indname]
   ([declaration_template]) by the function the translation assembles it
   with, its shape decided by the same first stage of the template, or
   [None] where it states none: for a family with no constructor, for [eq],
   and where inversion axioms are off for the sort of the family.  A family
   with no template has no inverse either.  For a [Prop]-sorted family with
   no parameter and no index the inverse is [$True] under the outer part of
   [tm], one alternative that states nothing; the translation builds that
   outer part alone, with no constructor read, so its fresh identifiers
   differ from those of [tm], and the formula is the same up to them.
   The first stage and the substitution of the solved fields draw fresh
   identifiers, as in the translation: a caller that only measures the
   formula gives them back ([Coqterms.with_unique_ids_returned]). *)
val generic_inverse : string -> Spec_rules.template -> coqterm option

(* [optional_scope ctx indname params] is whether optional output may be
   derived from the inverse of the family [indname] at [params] in [ctx]:
   [Ok ()] for a data family that [Coq_erasure.classify] finds regular at
   [params] and for a [Prop]-sorted predicate that gets an inverse with a
   branch.  Otherwise it is [Error] with the reason: "enum", "subset" (a
   subset at [params] or at the declaration), "singleton", "empty" (a class
   with no inhabitant, or a predicate with no constructor) or "no inversion"
   (a missing constructor, [eq], or inversion axioms switched off).  The
   reason "singleton" is never given, since the class is read only of a data
   family and [Coq_erasure.classify] finds [CPropSingleton] only of an
   inductive in [Prop]; it stays for the exhaustiveness of the match.  The
   classification is read with [~memoized:false] and the fresh identifiers
   given back. *)
val optional_scope :
  coqcontext -> string -> coqterm list -> (unit, string) result

(* What an informative index position is, by its type at the declaration's
   formal parameters: a stable data position, a saturated application of a
   data inductive outside [Prop] and [SProp], whose informativeness is then
   the same at every instance of the parameters; a type index, a sort; or
   not stable, a parameter variable or any other term.  Of the variables of
   a cover, only one at a stable data position of a non-indexed inductive
   whose constructors are all among the declarations is split. *)
type index_position = Data_position | Type_index | Not_stable

(* The cover of a family: whether it is a data family, not [Prop]-sorted,
   as the translation classifies the declaration for its inverse and its
   rules (Hammer DataPatternRules against PredicatePatternRules); the
   positions of its informative index positions, in order; and its
   leaves. *)
type family_cover = {
  fc_data : bool;
  fc_positions : index_position list;
  fc_cover : Spec_rules.candidate Spec_rules.cover;
}

(* [declaration_cover indname] is the cover of the family [indname] of the
   declarations, at its own parameters, and the axioms of its translation,
   or [Error] with the reason it has none: "not an inductive" where
   [indname] is no inductive of the declarations, such as a constant or an
   inductive that the search blacklist hides, which every caller sees, the
   diagnostic [Hammer_spec_cover] included; those of [optional_scope] at the
   formal parameters; "no index" for a family with no index; and "no stable
   index" for one whose informative index positions are none of them a
   stable data position or a type index.  A family with only type indices
   has the root alone as its cover.

   The cover is grown from the root, the tuple of the informative index
   formals of the template of the declaration ([declaration_template]), by
   [Spec_rules.walk_cover] under the limits of [Coq_transl_opts]
   ([Coq_transl_opts.spec_limits]): a node is a context of the formal
   parameters and of its variables with the tuple of its target patterns,
   every branch of the template is matched at them, and a variable at a
   stable data position is split into one child per constructor of its
   type, with fresh variables for the constructor's fields at the
   parameters of that type.  The allowances are the factors times the size
   and the clause estimate of the generic inverse ([generic_inverse]).  The
   candidate of a leaf is the rule of the alternatives of the survivors,
   assembled from the template at the leaf, at the node's parameters, its
   variables and its targets ([Spec_rules.template_at_targets]), under the
   antecedent of the generic inverse with the leaf's variables in the place
   of the informative index formals and stated as the inverse states the
   formals, so that it binds every variable it mentions: where the inverse
   states guards, the fields of every split are variables, an informative
   one with its guard and a proof with its proposition, a premise, and
   where it omits them, only the informative fields are, with no guard.
   Its consequent is that of a rule at a pattern
   ([Spec_rules.pattern_consequent]), with the premises of that antecedent.
   Only the constructor terms of the children and what their variables
   state are translated.  Every candidate is charged, so the cover is the
   same whichever switch of the pattern rules is set.

   A cover delivers nothing beyond its template.  Every child of a split is
   built on trial, and what its translation adds, axioms, structural
   dependencies and effects such as the ownership of a lift, is dropped,
   whether the split is admitted or not.  A child is side where its
   translation adds an axiom that the template does not deliver: one whose
   name is not among the axioms of the template's entry in the caches of
   the declarations, which every use of the template adds
   ([declaration_template]).  Every node below a side child is side too
   ([Spec_rules.candidate]): the rule of a side leaf may mention what was
   dropped, and is not emitted ([Spec_rules.emission]).  The rest of what
   a child adds the template delivers once it delivers the child's axioms.
   A structural dependency is recorded only with a lift: by the case lift
   that inspects the inductive, as it is minted, and by every use of a
   lift, which delivers the dependencies that the lift recorded, those of
   the lifts inside it included.  An ownership is recorded with a lift
   too, as it is minted or as a bundle that defines it is replayed.  A
   minted lift has axioms of its own, with a fresh name.  So a child whose
   axioms the template has uses only lifts that the template uses, and the
   template delivers their dependencies and the ownership of every lift
   that its axioms define with its axioms ([declaration_template]); the
   one ownership that it does not is that of the head of a replayed lambda
   lift that names a case or a fixpoint lift, which no translation reads.

   The template is built, or found, before any child, and a lift of a term
   that the template translated is found in the caches of the translation
   by the child that translates the term again, so the mark is a function
   of the declarations and of the settings: it does not depend on what was
   translated before, on whether the template was cached, or on whether
   [Hammer_spec_cover] or the translation of a problem asks for the cover.
   The lifts that a child minted stay in the caches of the translation,
   with their axioms and dependencies, and a later translation that meets
   the term of one of them delivers them, as it does for any cached lift.
   They are not kept among the lifts that a later lift may be linked to
   ([Hashing.without_registrations]): a link equation delivers nothing, and
   would name a symbol that the problem does not define.  So a later
   translation of such a term is served the child's lift, and no later lift
   is linked to it: with Hammer PredicatePatternRules or Hammer
   DataPatternRules set, a problem can lack a link that the problem with
   the switch unset states.  With both unset, the diagnostic
   [Hammer_spec_cover] computes the cover all the same and keeps the
   translation state, so a later [Hammer_dump_transl], [hammer_transl] or
   [Hammer_spec_template] with no [Hammer_cleanup] between can be served
   a child's lift and lack the link too; a problem that [hammer] or the
   hook translates begins with the caches cleared ([begin_problem]) and is
   not affected.

   The cover is computed only when this function is called, which the
   translation of a problem does for a family that it states the generic
   inverse of where the switch of the family's kind is set, Hammer
   PredicatePatternRules for a [Prop]-sorted family and Hammer
   DataPatternRules for a data family, and once for the population of the
   declarations: it is kept with the caches of the declarations, the first
   use is the cover as built and a later one is the cover under
   [Spec_rules.refresh_cover].  It keeps the limits and the settings it was
   computed under: a limit or a switch set between two uses takes effect
   for the family once the caches of the declarations are cleared.  Every
   use adds the axioms of the template and delivers its structural
   dependencies and the ownership of its lifts to what is being translated,
   as [declaration_template] does.  The walk follows the order of the
   constructors and of the positions only, so the cover is a function of
   the declarations and of the settings, up to the fresh names, whatever
   was translated before. *)
val declaration_cover : string -> (family_cover, string) result axioms_monad

(* Whether a family states the rule of the leaf [lf] of its cover, [Ok ()],
   or why not: "root" for the root, which has no candidate, and otherwise
   [Spec_rules.emission] of the leaf's candidate at its targets, with the
   finiteness of the inductives and the inductives of the constructors as
   the kernel records them.  The answer is the same for a [Prop]-sorted
   family and for a data family, and does not read the switches of the
   pattern rules: it says whether the rule is stated where the family's
   switch is set.  Under Hammer PredicatePatternRules for a [Prop]-sorted
   family, and Hammer DataPatternRules for a data family, the translation
   of the family adds, after its generic inverse, the axiom
   [$_inversion_<indname>$<n>] of each leaf whose rule is emitted, its
   candidate's rule, [n] the leaf's ordinal.  The rule of a data family
   holds the subject of its family atom, bound by the rule, and each
   surviving constructor states the equation of the subject with the
   constructor's spine, the spine of the template of the declaration, at
   its formal parameters, with the solutions of the fields substituted. *)
val leaf_emission :
  Spec_rules.candidate Spec_rules.leaf -> (unit, string) result

(* The number of covers computed since it was last taken, by
   [declaration_cover]; taking it sets it to zero. *)
val take_cover_count : unit -> int

(* The number of templates of local facts started since it was last taken,
   by the translations of the registered hypotheses whose types are
   admitted ([register_hypotheses]), those of the other families of their
   blocks included; taking it sets it to zero.  With Hammer
   LocalFacts unset no template is started. *)
val take_hyp_template_count : unit -> int

(* [keeping_counts f] is [f ()], with the two counts above as they were
   before it, whether it returns or raises. *)
val keeping_counts : (unit -> 'a) -> 'a

(* The owners of every axiom of the problem [write_problem] writes for the
   same names, the conjecture included: the declarations (the conjecture,
   the dependencies and their structural declarations) whose translated
   bundles hold the axiom.  An axiom in several bundles has all their owners.
   The fixed background axioms of every translation are in no bundle and
   have no owner.  The axioms come sorted by name and each owner list is
   sorted and without duplicates, both by [String.compare].  The axioms the
   TPTP writer adds itself (see [output_problem]) are not among them. *)
val problem_provenance : string (* conjecture name *) ->
  string list (* dependency names *) -> (string * string list) list
(* Writes the problem through the output function; returns the names of the
   axioms the TPTP writer adds itself (Tptp_out.write_fol_problem). *)
val output_problem : (string -> unit) (* output function *) ->
  string (* conjecture name *) -> string list (* dependency names *) ->
  string list
val write_problem : string (* file name *) -> string (* conjecture name *) ->
  string list (* dependency names *) -> unit
