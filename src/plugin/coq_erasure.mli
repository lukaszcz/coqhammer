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
(** The constructors, number of parameters, arity and sort of the inductive
    [name] in [Defhash]; [None] when [name] is not an inductive there. *)

val telescope_length : coqterm -> int
(** The number of products of [ty], read syntactically through [let]s. *)

val is_prop_inductive : coqterm -> coqterm -> bool
(** Whether the inductive of sort [ind_sort] and arity [ind_ty] is
    [Prop]-sorted. *)

val instantiate : index_formals -> coqterm list -> coqterm -> coqterm
(** [instantiate formals indices tm] substitutes the occurrence [indices]
    pointwise for the declared index [formals] in [tm].  The arities must agree. *)

type fixpoint_siblings = string -> string option list
(** The siblings of a constant [c] whose value is a fixpoint block, one entry
    per component: [Some s] for a constant [s] defined as the same block at
    that component, [None] for [c]'s own component or one with no such
    constant; [[]] when there is no block or no sibling.  It compares raw
    definitions, so [Coq_transl.index_siblings] supplies it. *)

val read_occurrence :
  siblings:fixpoint_siblings -> coqcontext -> index_formals ->
  coqterm list -> coqterm list
(** [read_occurrence ~siblings ctx index_formals indices] reads the indices
    of an occurrence of a family in [ctx], whose index telescope is
    [index_formals], as [constructor_index_data] reads the result indices of
    a constructor, so that both have their constructor heads exposed alike:
    with [Hammer IndexTerms] set, an index whose type is neither a
    proposition nor a sort is exposed; every other index is read as written,
    and so is every index when the positions cannot be decided. *)

val constructor_index_data :
  siblings:fixpoint_siblings -> coqterm list -> int -> string ->
  coqterm list * (string * coqterm) list
(** [constructor_index_data ~siblings params params_num cname] atomically
    returns the result-index patterns, with the indices at term positions
    exposed ([read_occurrence]), and the instantiated non-parameter constructor
    telescope of [cname].  Both components come from the same reading, so their
    globally refreshed constructor binders correspond.  Callers needing both
    must use this helper rather than destructing the constructor separately.
    For the lowered equality target [Equal (a, b)], the patterns are [[b]]. *)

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
(** Whether [ty] is [Prop], [Set] or [Type]. *)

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
    bound types, in the order of [ctx]. *)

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
    [indname params] in context [ctx].  Constructor telescopes, read as
    [constructor_index_data ~siblings] reads them, are instantiated with
    [params], then each non-parameter argument is tested with
    [Coq_typing.check_prop].  Unknown or unsupported shapes conservatively
    return [CRegular].  With [~memoized:false] the memo is neither read nor
    written; the class is the same.

    An instance classified [CSubset] or [CEnum] is [CRegular] when its guard
    expansion is cyclic or exceeds [opt_guard_expansion_budget] symbols, or
    when its declaration at its formal parameters is [CRegular] for that
    reason. *)

val guard_occurrence :
  (coqcontext -> string -> coqterm list -> ind_class) -> coqcontext ->
  coqterm -> (string * coqterm list * coqterm list * ind_class) option
(** [guard_occurrence class_of ctx ty] is the occurrence at [ty] in [ctx] of
    an inductive instance whose guard is expanded: its declaration, parameters
    and indices ([saturated_occurrence]) and its class
    [class_of ctx indname params] when that is [CSubset], [CEnum] or [CEmpty].
    [None] for any other type, with [opt_dependent_types] unset, and when
    reading or classifying the instance raises a noncritical error. *)

val proof_like_after_erasure : coqcontext -> coqterm -> bool
(** Whether [Coq_transl.convert_term] converts [tm] in [ctx] to the erased
    proof: a proof variable, or an application of [eq_refl], [eq_trans],
    [eq_sym] or [JMeq_refl] to at least its parameters. *)

val lifts_proposition : coqcontext -> coqterm -> bool
(** Whether the translation lifts [tm] in [ctx], when it is not
    [proof_like_after_erasure], to a [$_prop_] symbol of its own at each
    conversion: a connective, a negation, or a proposition that is not an
    application. *)

val is_membership_candidate : coqterm -> bool
(** Whether [ty] may get a membership bridge: [Hammer MembershipBridge] is
    set and the head of [ty], as written, is an inductive whose arity ends in
    [Set] or [Type]. *)

val slice_binds_type : coqcontext -> coqterm -> bool
(** Whether a variable of the [context_slice] of [ty] in [ctx] has a type
    whose target is a sort. *)

val has_membership_bridge :
  (coqcontext -> coqterm -> 'a option) -> coqcontext -> coqterm -> bool
(** Whether the [is_membership_candidate] [ty] in [ctx] gets a membership
    bridge, [occurrence] reading its expanded guard: [occurrence ctx ty] is
    not [None] and not [slice_binds_type ctx ty].  The translation still
    drops a bridge whose building mints an unshared lift. *)

val case_proof_dependencies : coqcontext -> coqterm -> string list option
(** [None] when the scrutinee of the case [tm] is an erased proof, and
    otherwise the proof variables of [ctx] that [tm] mentions, in the order of
    [ctx].  The translation shares the lift of the case through its canonical
    form only when this is [Some []]. *)

val is_arrow : coqcontext -> coqterm -> bool
(** Whether the product [ty] in [ctx] is not dependent and its domain is no
    proposition, so that [Coq_transl.remove_type] translates it as
    [$_arrow] applied to its domain and codomain. *)

val returns_proposition : coqcontext -> coqterm -> bool
(** Whether the return type of a case in [ctx] has a proposition as its
    target, so that [Coq_transl.case_lifting] states the case by its two
    propositional bounds. *)

val has_term_equation : coqterm -> bool
(** Whether the definition of a symbol by the proposition [body] is also
    stated by an equation of terms: [opt_prop_def_term_eqs] is set and [body]
    renders as [p(t)] for a Const-headed application [t]. *)

type definition_statement =
  | Def_lambda
  | Def_fixpoint
  | Def_case
  | Def_none
  | Def_type_unfolding
  | Def_equivalence of bool
  | Def_equation
(** How [Coq_transl.add_def_eq_axiom] states the definition of a symbol: by
    the lifting of a function, a fixpoint or a case under its name, by
    nothing (a symbol defined as itself), by the unfolding axiom of a type,
    by an equivalence, also by an equation of terms when the flag is set, or
    by an equation. *)

val definition_statement : string -> coqterm -> coqterm -> definition_statement
(** How the translation states the definition of [name] by [value] at the
    type [ty]. *)

val closed_definition : string -> coqterm -> coqterm -> coqdef
(** The definition of [name] by [value] at the closed type [ty], at
    [SortProp] when [ty] is a proposition and [SortType] otherwise. *)

val lift_definition :
  coqcontext -> string -> coqterm -> coqterm -> coqdef * coqterm
(** The definition of [name] standing for [value] at [ty] in [ctx], closed
    over the free variables of [value] and [ty], and the term that stands
    for [value]: [name] applied to those variables. *)

val classify_decl : siblings:fixpoint_siblings -> string -> ind_class option
(** Declaration-level classification when the result is independent of a
    particular parameter instance.  This is useful for optional declaration-level
    skips.  Parameterized declarations whose constructor fields mention their
    parameters return [None], because later parameter instantiations may change
    the proof/content classification. *)

val ctor_inductive : string -> string
(** The inductive of the constructor [cname], which must be in [Defhash],
    read from its kernel declaration without converting anything. *)

val constructor_argument_mask :
  siblings:fixpoint_siblings -> varying:string list -> coqcontext -> string ->
  coqterm list -> (int * bool list) option
(** [constructor_argument_mask ~siblings ~varying ctx cname args] is, when
    the application of [cname] to [args] in [ctx] is represented by a
    constructor pattern, the number of parameters of its inductive and
    whether each of [args] is informative (its instantiated type is not a
    proposition).  It is represented when [cname] is a constructor in
    [Defhash] of an inductive outside [Prop] and [SProp] whose constructors
    are all there; the application is saturated; the class of the instance
    is neither [CSubset], [CPropSingleton] nor [CEmpty]; every argument is
    decided; and each informative field stays informative at every instance
    of the variables [varying] of [ctx]. *)

val family_argument_mask :
  coqcontext -> string -> coqterm list -> bool list option
(** For an application of the inductive [family] to as many [args] in [ctx]
    as its evaluated arity has products ([Coq_typing.get_type_args]),
    whether each of [args] is informative (its instantiated type is no
    proposition); [None] for any other application or when that is not
    decided. *)

val mutual_block : string -> string list
(** The inductives of the mutual block of [indname], [indname] included, in
    the order of the block, as its kernel facts in [Defhash] record them;
    every inductive of the translation has them. *)

val same_mutual_block : string -> string -> bool
(** Whether [family] is in the [mutual_block] of [indname]. *)

val finite_inductive : string -> bool
(** Whether the kernel facts of [indname] in [Defhash] record it as
    inductive, not coinductive; [false] when it has no such record. *)

val has_erasable_content :
  siblings:fixpoint_siblings -> coqcontext -> coqterm -> bool
(** [has_erasable_content ~siblings ctx ty] scans [ty] for an inductive
    instance whose classification is [CEmpty], [CPropSingleton], [CSubset], or
    [CEnum].  The scan respects binders by extending [ctx]. *)
