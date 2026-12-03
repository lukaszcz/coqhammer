(* Classification of inductive instances for proof/content erasure. *)

open Coqterms

(** Classification of an instantiated inductive type [I params].  The
    classification is used by the extraction-factored translation to decide which
    constructor arguments are computationally informative and which are erased
    proofs.  The classifier itself only analyses existing definitions; it emits no
    axioms and has no translation side effects. *)
type index_eqs = (int * coqterm) list
(** Residual constructor equations, pairing a zero-based index position with
    its forded constructor pattern. *)

type index_formals = (string * coqterm) list
(** The declared index telescope, instantiated with occurrence parameters. *)

type enum_constructor = {
  enum_name : string;
  (** Constructor tag. *)
  enum_args : (string * coqterm) list;
  (** The instantiated, non-parameter constructor telescope in declaration order.
      Types have the solved arguments already substituted away, and provide the
      names needed to erase proof arguments when constructing the tag at an
      occurrence. *)
  enum_payloads : (string * coqterm) list;
  (** Propositional constructor arguments and their payload formulas. *)
  enum_solved : (string * int) list;
  (** Constructor argument names solved by their zero-based index position. *)
  enum_index_eqs : index_eqs;
  (** Residual equations of this constructor's forded form. *)
}
(** Forded metadata for one enumerated constructor. *)

type enum_data = {
  enum_constructors : enum_constructor list;
  (** Constructor entries in declaration order. *)
  enum_index_formals : index_formals;
  (** Common formals used by every constructor's payloads and residual patterns. *)
}
(** Forded metadata shared by an enumerated inductive instance. *)

type ind_class =
  | CEmpty
      (** No inhabitants are represented in the extracted program, as for
          ordinary empty inductives such as [False]. *)
  | CPropSingleton
      (** A [Prop]-sorted inductive satisfying CIC's singleton-elimination
          criterion: one constructor and all non-parameter constructor arguments
          are propositional.  Matches on such proofs may be erased to the unique
          branch.  Existentials such as [ex] are deliberately not classified this
          way because their witness is informative. *)
  | CSubset of {
      carrier_idx : int;
      (** Zero-based position, among non-parameter constructor arguments, of the
          unique informative carrier argument that remains after erasure. *)
      carrier_name : string;
      (** Binder name of the informative carrier in the instantiated constructor
          telescope.  Payload types may mention this name and guard expansion
          substitutes the guarded term for it before proposition translation. *)
      subset_args : (string * coqterm) list;
      (** The complete instantiated, non-parameter constructor telescope in
          declaration order.  Its types have the solved arguments already
          substituted away; consumers must use this retained telescope instead
          of destructing the constructor again, which would produce unrelated
          fresh binder names. *)
      prop_args : (string * coqterm) list;
      (** Propositional payload fields dropped by program extraction.  The types
          are instantiated with the actual inductive parameters and may mention
          the carrier variable. *)
      solved : (string * int) list;
      (** Constructor argument names solved by their zero-based index position. *)
      index_eqs : index_eqs;
      (** Residual equations of the constructor's forded form. *)
      index_formals : index_formals;
      (** Formals used by payloads and residual index patterns. *)
    }
      (** A [Set]/[Type]-sorted singleton with exactly one informative
          constructor argument and at least one propositional payload argument,
          e.g. [sig] or [sig2] and per-instance cases such as [prod A P] when
          [P : Prop].  Side conditions: the carrier type must not lead back to
          the inductive through another constructor telescope (Letouzey's
          non-recursive-carrier condition), and a purely informative one-field
          wrapper is kept [CRegular] instead of being collapsed. *)
  | CEnum of enum_data
      (** An inductive whose constructors have no residual informative arguments
          after instantiation.  Extracted values are constructor tags; the record
          retains the complete forded constructor metadata and the common index
          formals needed to instantiate tags, payloads, and equations at a
          saturated occurrence. *)
  | CRegular
      (** No erasure-specific simplification is justified.  The existing
          constructor, inversion, and typing translation remains the sound
          fallback. *)

val get_inductive : string -> (string list * int * coqterm * coqterm) option
(** [get_inductive name] is the declaration of the inductive [name] in
    [Defhash]: its constructors in declaration order, its number of
    parameters, its arity and its sort; [None] when [name] is not an
    inductive there. *)

val telescope_length : coqterm -> int
(** [telescope_length ty] is the number of products of [ty], read
    syntactically through [let]s: the number of arguments that saturate a
    head of type [ty]. *)

val is_prop_inductive : coqterm -> coqterm -> bool
(** [is_prop_inductive ind_sort ind_ty] is whether the inductive of sort
    [ind_sort] and arity [ind_ty] (as [get_inductive] gives them) is
    [Prop]-sorted, as the classification decides it. *)

val instantiate : index_formals -> coqterm list -> coqterm -> coqterm
(** [instantiate formals indices tm] substitutes the occurrence [indices]
    pointwise for the declared index [formals] in [tm].  The arities must agree. *)

type fixpoint_siblings = string -> string option list
(** The siblings of a definition [c] whose value is a fixpoint block, one
    entry per component: [Some s] for a constant [s] defined as the same block
    at that component, [None] for [c]'s own component and for one with no
    such constant, and [[]] for no block or none to name.  The lookup compares
    raw definitions, which this module cannot reach: it is
    [Coq_transl.index_siblings], which has none with [Hammer MutualFixpoints]
    unset. *)

type constructor_result = {
  result_head : coqterm;
  (** The head of the result: the constructor's inductive, or for the lowered
      equality the whole [Equal (a, b)]. *)
  result_exposed : coqterm list;
  (** The arguments of the result, parameters included, with every index at a
      term position read by the exposure: the view of matching and inversion.
      Introduction keeps the declared type, as the declaration writes it. *)
  result_fields : (string * coqterm) list;
  (** The telescope of the constructor, parameters included, which the
      arguments are expressed in. *)
}
(** The result type of a constructor read by [read_constructor]. *)

val read_constructor :
  siblings:fixpoint_siblings -> string -> constructor_result
(** [read_constructor ~siblings cname] is the one reader of the result indices
    of the constructor [cname].  With [Hammer IndexTerms] set, the declared
    type is split syntactically: its binders are refreshed once and the
    telescope is peeled without evaluating it.  Every index at a position whose
    type is neither a proposition nor a sort is exposed.  Along the
    application spines a let is zeta-reduced and a cast dropped, in the index
    as written and in what an unfolding produces; each term is then
    head-reduced under the [opt_whnf_budget] fuel, refolding named fixpoints
    and binding the other components of a block to the constants [siblings]
    names; a variable is the reading, a saturated constructor application
    keeps its head and has its arguments at term positions exposed in turn,
    and anything else is read as written.  The translation of an exposed index
    lifts no form -- an abstraction, a case, a fixpoint, a cast, a let, a
    product, a formula -- that the translation of the index as written does
    not: an index whose exposure runs out of fuel, exceeds 256 nodes or holds
    such a form that the index as written lacks is read whole as written, its
    lets and casts contracted unless their zeta-reduction exceeds 256 nodes.
    When the switch is unset, when the split result is not an application of
    the constructor's own inductive, or when as many products as that
    application has arguments cannot be peeled off the inductive's arity --
    the arity is peeled as written, and a part that is not yet a product is
    head-reduced under the same fuel -- the declared type is evaluated by
    [Coq_typing.destruct_type_app] instead, and the reading is its result. *)

val read_occurrence :
  siblings:fixpoint_siblings -> coqcontext -> index_formals ->
  coqterm list -> coqterm list
(** [read_occurrence ~siblings ctx index_formals indices] reads the indices
    [indices] of an occurrence of a family in [ctx], whose index telescope at
    the occurrence's parameters is [index_formals] ([index_formals_of]), as
    [read_constructor] reads the result indices of a constructor: with
    [Hammer IndexTerms] set, every index at a position of [term_index_mask]
    is exposed as an index of a constructor is, and the others are read as
    written; with it unset, every index is read as written.  So a pattern of
    a constructor and an index of an occurrence, read at the same position,
    have their constructor heads exposed alike.  Where the mask cannot be
    decided, every index is read as written, as for a constructor. *)

val constructor_index_data :
  siblings:fixpoint_siblings -> coqterm list -> int -> string ->
  coqterm list * (string * coqterm) list
(** [constructor_index_data ~siblings params params_num cname] atomically
    returns the result-index patterns, in the exposed view of
    [read_constructor], and the instantiated non-parameter constructor
    telescope of [cname].  Both components come from the same reading, so
    their globally refreshed constructor binders correspond.  Callers needing
    both must use this helper rather than destructing the constructor
    separately.  For the lowered equality target [Equal (a, b)], the patterns
    are [[b]]. *)

val index_formals_of : index_formals -> coqterm list -> int -> index_formals
(** [index_formals_of type_args params params_num] is the index suffix of an
    inductive's declared telescope [type_args], instantiated at the occurrence
    [params].  The destructed telescope is taken as an argument rather than the
    arity itself: [Coq_typing.get_type_args] refreshes every binder, so a
    caller that already destructed the arity must pass its own result instead
    of provoking a second, differently named one. *)

val informative_index_mask : coqcontext -> index_formals -> bool list
(** [informative_index_mask ctx index_formals] is the informative/propositional
    verdict of every position of an index telescope, decided left to right in
    the extended context.  Kept fording patterns, emitted index equalities and
    rigid-clash branch pruning all key off the same positions, so they must all
    read this one mask. *)

val is_sort : coqterm -> bool
(** [is_sort ty] is whether [ty] is one of the sorts [Prop], [Set] and
    [Type]. *)

val term_index_mask : coqcontext -> index_formals -> bool list
(** [term_index_mask ctx index_formals] is, for every position of an index
    telescope, whether the index there is a term: its type is neither a
    proposition nor a sort.  It refines [informative_index_mask], which holds
    a position informative when its type is not a proposition, so that a
    position whose type is a sort, an index that is a type, is informative
    there and not here. *)

type forded_index = {
  ford_arg : string;
  (** Name of the constructor argument this index position solves. *)
  ford_arg_index : int;
  (** Its zero-based position in the non-parameter constructor telescope. *)
  ford_index_pos : int;
  (** The zero-based index position that fords it. *)
  ford_value : coqterm;
  (** The term the argument is instantiated with instead of being quantified. *)
}
(** One constructor argument solved by fording. *)

type fording = {
  ford_solved : forded_index list;
  (** Solved arguments, in index-position order. *)
  ford_patterns : coqterm list;
  (** All result-index patterns, with the solved arguments instantiated. *)
  ford_eqs : index_eqs;
  (** The informative positions that were not solved, with their patterns. *)
}
(** The result of applying the fording rule to one constructor. *)

val ford_indices :
  bool list -> coqterm list -> (string * coqterm) list -> coqterm list -> fording
(** [ford_indices mask replacements args patterns] applies the fording rule to
    the result-index [patterns] of one constructor whose non-parameter telescope
    is [args].  A position solves a constructor argument when it is informative
    per [mask], its pattern is that bare argument and no earlier position
    already solved it; the argument is then instantiated with the corresponding
    entry of [replacements] -- the index formals for the classification, the
    occurrence's actual indices for a case branch -- rather than quantified.
    Every other informative position yields a residual equation.  This is the
    one implementation of the rule: the guard path and the case path must ford
    the same positions, or a family would receive index equations in its guards
    that its branch equations do not match.

    The three lists are walked in lockstep and the walk stops with the shortest,
    leaving the remaining patterns untouched; a case occurrence which does not
    expose its family passes no indices and an empty mask, and fords nothing.
    A caller which requires the three to align must check that itself. *)

val budgeted_whnf : coqterm -> coqterm
(** [budgeted_whnf tm] head-normalizes [tm] under the [opt_whnf_budget] fuel,
    resolving constants through [Defhash].  Only the head is exposed, and only
    as far as the fuel reaches; a term whose head could not be exposed comes
    back unreduced, which every caller must read as the conservative answer.
    The fuel is what keeps a type-level function from being unfolded wholesale
    merely to answer a question about its head. *)

val saturated_occurrence : coqterm -> (string * coqterm list * coqterm list) option
(** [saturated_occurrence ty] head-normalizes [ty] and, when the result is an
    exactly saturated application of an inductive, returns that inductive's
    name, its parameters and its indices.  This is the one definition of an
    exactly saturated occurrence: the guard path and the case path must
    recognize the same occurrences, or a family would receive index equations
    in its guards without the matching branch pruning.  The normalization is
    the budgeted head reduction of [opt_whnf_budget], which exposes an
    inductive head without risking the type-level unfolding blow-up. *)

val context_slice : coqcontext -> coqterm list -> coqcontext
(** [context_slice ctx tms] is the part of [ctx] that [tms] depend on: the
    bindings of their free variables, closed under the free variables of the
    bound types, in the order of [ctx].  The classification of an occurrence
    is keyed on the slice of its parameters. *)

val occurrence_indices : string -> coqterm -> coqterm list option
(** [occurrence_indices indname ty] recovers the indices of [ty] as a
    [saturated_occurrence] of [indname].  An inductive declaring no index is exempt from that validation
    and always yields [Some []]: [Coq_convert] lowers the logical inductives to
    the FOL formers, so a scrutinee typed by one of them is no longer an
    application of the inductive in any syntactic sense, and it has no index to
    recover either way.  For the exact inductive registered as [core.eq.type],
    the lowered representation [Equal (a, b)] returns [Some [b]]. *)

val clear : unit -> unit
(** Clear the classification memo table.  The memo does not record [Defhash],
    which the classification reads for the declaration itself and for the type
    of every constant its key mentions -- a local hypothesis among them, since
    hypotheses reach the translation as constants.  It is therefore valid for
    one [Defhash] population only, and every point that changes that population
    must clear it. *)

val unford_telescope :
  index_formals -> (string * int) list -> (string * coqterm) list ->
  (string * coqterm) list
(** [unford_telescope index_formals solved args] restores the ordinary
    constructor telescope from a retained one.  [subset_args] and [enum_args]
    refer to every solved argument through the index formal that fords it,
    which only a consumer holding the occurrence's indices can instantiate; a
    consumer holding the constructor's own arguments instead -- a constructor
    application rather than a typing occurrence -- substitutes each such formal
    back to the argument it stands for. *)

val classify :
  ?memoized:bool -> siblings:fixpoint_siblings -> coqcontext -> string ->
  coqterm list -> ind_class
(** [classify ~siblings ctx indname params] classifies the inductive instance
    [indname params] in context [ctx].  Constructor telescopes, read with
    [read_constructor ~siblings], are instantiated with [params], then each
    non-parameter argument is tested with [Coq_typing.check_prop].  Unknown or
    unsupported shapes conservatively return [CRegular].  With
    [~memoized:false] the memo is neither read nor written: the class is the
    one the memo would serve, and a later classification of the instance
    finds the memo as this one found it.

    With [opt_guard_expansion_bounds], an instance classified [CSubset] or
    [CEnum] whose guard expansion is cyclic or holds more than
    [opt_guard_expansion_budget] symbols is [CRegular], and so is one whose
    declaration is at its formal parameters, when [classify_decl] classifies
    the declaration.  The verdict is decided before the class is memoized,
    by a symbolic walk of the expansion which reads the declarations and not
    the memo, so it is a function of the instance -- the declaration, its
    parameters and their context slice, up to the names of binders -- and of
    [Defhash], and every consumer of the class sees it.  When the environment
    variable [COQHAMMER_STAGE_R_LOG] names a file, the verdicts the bounds
    change are appended to it, one line
    [class<TAB>declaration<TAB>parameters<TAB>cycle] or [...<TAB>budget] per
    instance and [Defhash] population; a line that cannot be written is
    dropped, with a warning. *)

val guard_occurrence :
  (coqcontext -> string -> coqterm list -> ind_class) -> coqcontext ->
  coqterm -> (string * coqterm list * coqterm list * ind_class) option
(** [guard_occurrence class_of ctx ty] is the occurrence at [ty] in [ctx] of
    an inductive instance whose guard is expanded: its declaration, parameters
    and indices as [saturated_occurrence] gives them, and its class
    [class_of ctx indname params] when that is [CSubset], [CEnum] or [CEmpty];
    [None] for any other type, with [opt_dependent_types] unset, and for an
    instance that raises an error while it is read or classified, but an
    error that [CErrors.noncritical] does not hold of, which propagates.  It
    is the one reading of an expanded guard, the translation's with
    [classify] and the bounds' with the class before them. *)

val proof_like_after_erasure : coqcontext -> coqterm -> bool
(** [proof_like_after_erasure ctx tm] is whether the translation converts
    the term [tm] in [ctx] to the erased proof: a proof variable, or an
    application of [eq_refl], [eq_trans], [eq_sym] or [JMeq_refl] to at least
    its parameters. *)

val lifts_proposition : coqcontext -> coqterm -> bool
(** [lifts_proposition ctx tm] is whether the translation lifts the term
    [tm] in [ctx], when it is not [proof_like_after_erasure], to a symbol of
    its own at each conversion: a connective, a negation, or a proposition
    that is not an application. *)

val is_membership_candidate : coqterm -> bool
(** [is_membership_candidate ty] is whether [Hammer MembershipBridge] is set
    and the head of [ty], as written, is an inductive type whose arity ends in
    [Set] or [Type]: the terms that may get a membership bridge. *)

val slice_binds_type : coqcontext -> coqterm -> bool
(** [slice_binds_type ctx ty] is whether a variable of the [context_slice]
    of [ty] in [ctx] has a type whose target is a sort. *)

val has_membership_bridge :
  (coqcontext -> coqterm -> 'a option) -> coqcontext -> coqterm -> bool
(** [has_membership_bridge occurrence ctx ty] is whether the
    [is_membership_candidate] [ty] in [ctx] gets a membership bridge, when
    [occurrence] reads its expanded guard: [occurrence ctx ty] is not [None]
    and not [slice_binds_type ctx ty]. *)

val case_proof_dependencies : coqcontext -> coqterm -> string list option
(** [case_proof_dependencies ctx tm] is [None] when the scrutinee of the case
    [tm] is an erased proof, and otherwise the proof variables of [ctx] that
    [tm] mentions, in the order of [ctx].  The lift of the case is shared
    through the canonical form of the case in its context only when this is
    [Some []]. *)

val is_arrow : coqcontext -> coqterm -> bool
(** [is_arrow ctx ty] is whether the product [ty] in [ctx] is an arrow,
    translated as the application of [$_arrow] to its domain and codomain:
    it is not dependent and its domain is no proposition. *)

val returns_proposition : coqcontext -> coqterm -> bool
(** [returns_proposition ctx return_type] is whether the return type of a
    case in [ctx] has a proposition as its target, so that the case is
    stated by its two propositional bounds. *)

val has_term_equation : coqterm -> bool
(** [has_term_equation body] is whether the definition of a symbol by the
    proposition [body] is also stated by an equation of terms: [body] renders
    as the formula [p(t)] of a Const-headed application [t], whose
    definitional equivalence has a term on each side, and
    [opt_prop_def_term_eqs] is set. *)

type definition_statement =
  | Def_lambda
  | Def_fixpoint
  | Def_case
  | Def_none
  | Def_type_unfolding
  | Def_equivalence of bool
  | Def_equation
(** How the translation states the definition of a symbol: by the lifting of
    a function, of a fixpoint or of a case under its name, by nothing, by the
    unfolding axiom of a type, by an equivalence, with an equation of terms
    when the flag is set, or by an equation. *)

val definition_statement : string -> coqterm -> coqterm -> definition_statement
(** [definition_statement name value ty] is how the translation states the
    definition of the symbol [name] by [value] at the type [ty]. *)

val closed_definition : string -> coqterm -> coqterm -> coqdef
(** [closed_definition name value ty] is the definition of the symbol [name]
    by [value] at the closed type [ty], at the sort [SortProp] when [ty] is a
    proposition and [SortType] otherwise. *)

val lift_definition :
  coqcontext -> string -> coqterm -> coqterm -> coqdef * coqterm
(** [lift_definition ctx name value ty] is the definition of the symbol
    [name] standing for [value] at [ty] in [ctx], closed over the free
    variables of [value] and [ty], with the term that stands for [value]:
    [name] applied to those variables. *)

val log_decision : (unit -> string list) -> unit
(** [log_decision fields] appends the line of the [fields ()], separated by
    tabs, to the decision log that the environment variable
    [COQHAMMER_STAGE_R_LOG] names, if any, in one write in append mode; the
    fields are computed only then.  A line that cannot be written is dropped,
    with a warning on the first one of the process, and changes nothing that
    is translated. *)

val log_optional_decision : (unit -> string list option) -> unit
(** [log_optional_decision fields] is [log_decision] for a line that may
    not exist: where the log is written, the line of [fields ()] when it is
    [Some], and no line when it is [None]; [fields] is not called
    otherwise. *)

val without_decision_log : (unit -> 'a) -> 'a
(** [without_decision_log f] is [f ()] with no line written to the decision
    log, whether it returns or raises: for a translation that writes no
    problem, whose decisions a log shared with written problems must not
    hold. *)

val classify_decl : siblings:fixpoint_siblings -> string -> ind_class option
(** Declaration-level classification when the result is independent of a
    particular parameter instance.  This is useful for optional declaration-level
    skips.  Parameterized declarations whose constructor fields mention their
    parameters return [None], because later parameter instantiations may change
    the proof/content classification. *)

val ctor_inductive : string -> string
(** [ctor_inductive cname] is the inductive of the constructor [cname], as
    the name term of the kernel's declaration of [cname] records it
    ([Defhash.source], [Hh_term.constructor_inductive]); asking it converts
    nothing.  A name with no such record raises [Hammer_errors.HammerError]:
    the name is asked of a constructor met in a pattern or a branch, whose
    declaration the caller has read. *)

val dependent_ctor : string -> bool
(** [dependent_ctor cname] is whether the constructor [cname] has a field
    whose type depends on an earlier field, as the second field of [existT]
    does, a proof field included ([evSS]), as the kernel records it with the
    entry of [cname] in [Defhash]: [Hammer_main.has_dependent_field], the
    notion on which reconstruction chooses the dependent tactics.  A name
    with no such record raises [Hammer_errors.HammerError]. *)

val constructor_argument_mask :
  siblings:fixpoint_siblings -> varying:string list -> coqcontext -> string ->
  coqterm list -> (int * bool list) option
(** [constructor_argument_mask ~siblings ~varying ctx cname args] is, when
    the application of [cname] to [args] in [ctx] is represented by a
    constructor pattern, the number of parameters of its inductive and
    whether each of [args] is informative: its type in the telescope of
    [cname], instantiated with the arguments before it, is not a
    proposition.  It is represented when [cname] is a constructor in
    [Defhash] of an inductive outside [Prop] and [SProp] whose constructors
    are all there; the application is saturated; the class of the inductive
    at the parameters among [args] is neither [CSubset], [CPropSingleton]
    nor [CEmpty], read with [~memoized:false]; every argument is decided to
    be informative or not; and the mask of the fields is determined at
    every instance of the variables [varying] of [ctx].

    The mask is determined when the conclusion of the type of each
    informative field, after its products, lets and casts, in weak head
    normal form under the budgeted head reduction, is a sort, an inductive,
    a constant that does not unfold, or a variable not in [varying]; or any
    other term that mentions no variable of [varying].  A proof field stays
    a proof at every instance, its type being a proposition.  Why: a
    pattern is read once, at the variables of [ctx], and a rule that states
    it is applied at every instance of [varying].  At an instance where an
    informative field becomes a proof the translation drops it, so the
    constructor's spine there has fewer arguments than the pattern, and a
    rule stated with the pattern would assume that one spine is uniform
    across the two instances.  [vcons A n x u] is determined where [A] is a
    parameter of the declaration, at which every spine of its inverse is
    read, and is not where [A] is a variable of [varying], which a
    constructor may instantiate with a proposition and another with a data
    type; nor is a field of type [nat -> A], [id A] or [forall n, P n],
    with [A] or [P] in [varying], or of a type [match b with true => True |
    false => nat end] with [b] in [varying]; a field of type [list A] is
    data whatever [A] is, and is determined.  The fresh identifiers the
    reading consumes are given back. *)

val family_argument_mask :
  coqcontext -> string -> coqterm list -> bool list option
(** [family_argument_mask ctx family args] is, for a saturated application of
    the inductive [family] to [args] in [ctx], whether each of [args] is
    informative, its type in the arity of [family] instantiated with the
    arguments before it being no proposition; [None] for any other
    application, or when that is not decided.  The application is saturated
    when [args] are as many as the products of the evaluated arity
    ([Coq_typing.get_type_args]), which counts those of a definition the
    arity ends in, as [relation A].  The fresh identifiers the reading
    consumes are given back. *)

val mutual_block : string -> string list
(** [mutual_block indname] are the inductives of the mutual block of the
    inductive [indname], [indname] included, in the order of the block, as
    the kernel records them with the entry of [indname] in [Defhash]
    ([Hh_term.Inductive_facts]).  An [indname] with no such record raises
    [Hammer_errors.HammerError]. *)

val same_mutual_block : string -> string -> bool
(** [same_mutual_block indname family] is whether the inductive [family] is
    of the mutual block of the inductive [indname] ([mutual_block]).  An
    [indname] with no record raises [Hammer_errors.HammerError]. *)

val finite_inductive : string -> bool
(** [finite_inductive indname] is whether the kernel records [indname], in
    its entry in [Defhash], as an inductive of an inductive block, not a
    coinductive one ([Hh_term.Inductive_facts]); [false] where [indname]
    has no such record. *)

val has_erasable_content :
  siblings:fixpoint_siblings -> coqcontext -> coqterm -> bool
(** [has_erasable_content ~siblings ctx ty] scans [ty] for an inductive
    instance whose classification is [CEmpty], [CPropSingleton], [CSubset], or
    [CEnum].  The scan respects binders by extending [ctx]. *)
