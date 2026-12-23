(* Classification of inductive instances for proof/content erasure. *)

open Coqterms

(** Classification of an instantiated inductive type [I params].  The
    classification is used by the extraction-factored translation to decide which
    constructor arguments are computationally informative and which are erased
    proofs.  The classifier only analyses existing definitions; it emits no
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

val complete_inductive : string list -> bool
(** Whether every constructor in [constrs], an inductive's kernel constructor
    list, is declared in [Defhash].  [Defhash] holds every searchable global,
    but a Search Blacklist entry can hide a constructor while its inductive
    stays visible; a translation that quantifies over all constructors is then
    omitted, since a blacklisted constructor never enters the problem. *)

val telescope_length : coqterm -> int
(** The number of products of [ty], read syntactically through [let]s. *)

val is_prop_inductive : coqterm -> coqterm -> bool
(** Whether the inductive of sort [ind_sort] and arity [ind_ty] is
    [Prop]-sorted. *)

val instantiate : index_formals -> coqterm list -> coqterm -> coqterm
(** [instantiate formals indices tm] substitutes the occurrence [indices]
    pointwise for the declared index [formals] in [tm].  The arities must agree. *)

val fixpoint_siblings : string -> string option list
(** [fixpoint_siblings c] are, by component, the constants defined as the
    other components of the fixpoint block that [c] is defined as: [Some s]
    for a constant [s] of [c]'s module, named as the block's binder at that
    component, whose raw value ([Defhash.source]) is the same block at that
    component; [None] for [c]'s own component or one with no such constant;
    [[]] when the raw value of [c] is not [fun xs => fix_k B] (or [cofix])
    with at least two components, and without [Hammer MutualFixpoints]. *)

val read_occurrence :
  coqcontext -> index_formals -> coqterm list -> coqterm list
(** [read_occurrence ctx index_formals indices] reads the indices
    of an occurrence of a family in [ctx], whose index telescope is
    [index_formals], as [constructor_index_data] reads the result indices of
    a constructor, so that both have their constructor heads exposed alike:
    with [Hammer IndexTerms] set, an index whose type is neither a
    proposition nor a sort is exposed; every other index is read as written,
    and so is every index when the positions cannot be decided. *)

val constructor_index_data :
  coqterm list -> int -> string -> coqterm list * (string * coqterm) list
(** [constructor_index_data params params_num cname] atomically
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

val occurrence_indexing :
  coqcontext -> string -> coqterm -> index_formals Lazy.t ->
  (coqterm list * bool list) option
(** [occurrence_indexing ctx indname ty index_formals] is the
    {!occurrence_indices} of [ty] with their {!informative_index_mask}: which
    of the indices are forded, and which contribute an index premise.  It is
    [None] where [ty] does not expose the family, and also where a position of
    [index_formals] cannot be classified: a case then states no index equation
    and prunes no branch, which only weakens its axioms, while an exception
    would abort the translation in every prover process and lose the goal.
    The formals are forced only where there are indices. *)

val clear : unit -> unit
(** Clear the memo tables of the classification and of the constructor
    readings.  The memo does not record [Defhash],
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
  coqcontext -> string -> coqterm list -> ind_class
(** [classify ctx indname params] classifies the inductive instance
    [indname params] in context [ctx].  Constructor telescopes, read as
    [constructor_index_data] reads them, are instantiated with
    [params], then each non-parameter argument is tested with
    [Coq_typing.check_prop].  Unknown or unsupported shapes conservatively
    return [CRegular]. *)

(** The constructor of an [ind_class], without its data. *)
type class_tag = TEmpty | TPropSingleton | TSubset | TEnum | TRegular

val classify_tagged :
  coqcontext -> string -> coqterm list -> class_tag * ind_class Lazy.t
(** [classify ctx indname params], suspended, with its tag.  Once an
    occurrence at the same key has been classified, the tag is read from the
    memo of [classify], and only forcing the class rebuilds a [CSubset] or
    [CEnum] record. *)

val is_subset_decl : string -> bool
(** Whether the inductive is a [CSubset] at every instance of its parameters.
    [false] for a declaration whose constructor fields mention its parameters,
    because later parameter instantiations may change the proof/content
    classification. *)

val ctor_inductive : string -> string
(** The inductive of the constructor [cname], which must be in [Defhash],
    read from its kernel declaration without converting anything. *)

val constructor_argument_mask :
  varying:string list -> coqcontext -> string -> coqterm list ->
  (int * bool list) option
(** [constructor_argument_mask ~varying ctx cname args] is, when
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

val keeps_arguments : coqcontext -> string -> coqterm list -> bool
(** Whether an application of [name] in [ctx] that is translated to one to
    [args] has just the arguments [args].  The translation leaves out some
    proofs and replaces an element of a subset by its carrier, depending on how
    they are written, so this holds when no argument, and none that may follow,
    can be a proof or an element of a subset, by its type at this instance.
    Each of [args] has to be a term that the translation left as it was.  A
    variable that is not in [ctx] is of an unknown type. *)

val mutual_block : string -> string list
(** The inductives of the mutual block of [indname], [indname] included, in
    the order of the block, read from the kernel by name. *)

val finite_inductive : string -> bool
(** Whether [indname] has an entry in [Defhash] and is, in the kernel, an
    inductive, not coinductive. *)

val has_erasable_content : coqcontext -> coqterm -> bool
(** [has_erasable_content ctx ty] scans [ty] for an inductive
    instance whose classification is [CEmpty], [CPropSingleton], [CSubset], or
    [CEnum].  The scan respects binders by extending [ctx]. *)
