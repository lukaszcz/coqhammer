(* The first-order pattern language of constructor indices, the record of an
   inductive family's translated inverse, and the bounded structural matcher
   that compares a constructor's index patterns with target patterns. *)

open Coqterms

(* A pattern is read once from a typed term, so which arguments of a
   constructor are parameters, informative fields or proofs is recorded when
   it is built and never recomputed from a first-order term.  The translated
   terms in a pattern, the parameters of a [PCtor] and the term of a
   [PStuck], are first-order: they bind no variable. *)
type pat =
  | PVar of string
  (* a variable: on the pattern side a field of the constructor, which may be
     solved, or else rigid; on the target side a variable that may be split,
     and rigid *)
  | PCtor of string * coqterm list * pat list
  (* a constructor of a data or coinductive inductive; its translated,
     retained parameters; its informative fields in order, proof fields
     skipped.  An application with a proof argument that the translation
     keeps, a constant or a lemma application, is a [PStuck] *)
  | PStuck of coqterm
  (* any other term, translated; compared by identity only *)

(* The translated term of a pattern: [PCtor (d, qs, fs)] is [d] applied to
   [qs] and then to the terms of [fs]. *)
val term_of_pat : pat -> coqterm

(* [subst_pat y p q] replaces the field [y] by the pattern [p] in [q], in
   the translated terms by [term_of_pat p]. *)
val subst_pat : string -> pat -> pat -> pat

type item =
  | Field of string * coqterm
  (* an informative field and its translated guard *)
  | Payload of coqterm
  (* a proof field, as its translated proposition *)

(* An occurrence of the inductive's mutual block in a field or a payload of
   a branch (see the implementation for which occurrences are known). *)
type recursive_entry = {
  re_family : string;
  (* the family of the occurrence *)
  re_subject : string option;
  (* the field, for a field, and [None] for a payload *)
  re_same_params : bool;
  (* whether it is known and at the parameters of the branch's own family
     instance *)
  re_indices : pat list option;
  (* the patterns of the informative index positions, with the earlier
     informative fields as variables; [None] where it is not known *)
}

(* One constructor of a family, translated once at the template's
   parameters. *)
type branch = {
  br_ctor : string;
  br_telescope : item list;
  (* the constructor's fields, in telescope order *)
  br_indices : pat list;
  (* one per informative index position, with the fields as variables *)
  br_spine : coqterm option;
  (* the translation of the constructor applied to the parameters and the
     fields, for a data family *)
  br_recursive : recursive_entry list;
  (* the occurrences of the mutual block in the fields and payloads, in
     telescope order *)
}

(* A variable of the outer part of an inverse, as the inverse states it. *)
type formal =
  | Informative of string * coqterm option
  (* an informative variable, bound, with its translated guard, or [None]
     where the inverse omits it (Hammer InversionGuardOmission) *)
  | Proof of string * coqterm
  (* a variable whose type is a proposition: its translated proposition, a
     premise of the inverse, in which the variable is substituted by its
     proof cast; under Hammer ClosureGuards the inverse binds it instead,
     and the term is its translated guard *)

(* The generic inverse of a family at one instance of its parameters, kept
   in pieces.  The pieces of a branch can mention the informative index
   formals, so a formula assembled at other targets takes the branch through
   [branch_at_targets] first. *)
type template = {
  tm_params : formal list;
  (* the formal parameters, in telescope order; empty at actual
     parameters *)
  tm_formals : formal list;
  (* the index formals, in telescope order: their informative entries are
     in the order of the positions of [br_indices] *)
  tm_subject : string option;
  (* the variable of the inhabitant, bound, for a data family, and under
     Hammer ClosureGuards for a [Prop]-sorted one *)
  tm_atom : coqterm;
  (* what the inverse states of the subject: its guard at the family when
     it is bound, else the family's proposition over the formals *)
  tm_branches : branch list;
}

(* [tm] with fresh names for every binder it binds, so that no two formulas
   share a binder name. *)
val refresh_template : template -> template

(* The name of a variable of the outer part. *)
val formal_name : formal -> string

(* [branch_at_targets tm ~targets br] is the branch [br] of [tm] with the
   targets, one per informative index formal, in the place of those
   formals. *)
val branch_at_targets : template -> targets:pat list -> branch -> branch

(* [template_at_targets tm ~params ~variables ~targets] is [tm] at a node
   of its own: at the parameters named [params] and at [targets], over the
   variables [variables] in the place of the informative index formals. *)
val template_at_targets :
  template -> params:string list -> variables:formal list ->
  targets:pat list -> template

(* The pattern in the form of the diagnostics. *)
val string_of_pat : pat -> string

type outcome =
  | Clash
  (* two distinct constructors of one data inductive meet: the branch is
     impossible at the targets *)
  | Match of (string * pat) list * (pat * pat) list
  (* the solved fields with their solutions, in solving order, and the
     residual equations [(target, pattern)] *)

(* What a trial of one branch rests on besides the family's inverse: the
   names of the local equalities it consulted, in the order of first use and
   each once. *)
type used = { local_eqs : string list }

(* Local equalities prepared for the matcher ([match_indices]). *)
type local_equalities

(* [prepare_local_equalities eqs] prepares the unconditional equalities
   [(name, lhs, rhs)] in the order of the caller, once for every match. *)
val prepare_local_equalities : (string * pat * pat) list -> local_equalities

(* No local equality. *)
val no_local_equalities : local_equalities

(* [match_indices ~ctor_inductive ~local_eqs ~targets br] compares the
   targets with [br.br_indices], position by position, with no reduction and
   no search; the fields of [br] are fresh, and [ctor_inductive d] is the
   inductive of the constructor [d].  The walk goes on past a clash, so
   [used] holds every equality that the whole trial consulted. *)
val match_indices :
  ctor_inductive:(string -> string) ->
  local_eqs:local_equalities ->
  targets:pat list -> branch -> outcome * used

(* An alternative of a rule: the disjunct a constructor contributes, kept in
   pieces.  [alt_links] are the witnesses and the conjuncts of its fields and
   payloads, in telescope order; a witness binds the links after it and the
   equations.  [alt_equations] are its equations, stated after the links.
   [alt_recursive] are the recursive entries of its branch at the match. *)
type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
  alt_recursive : recursive_entry list;
}

(* [alternative ~subject br solved residual] is the alternative of the branch
   [br] at the match [Match (solved, residual)], with [subject] the variable
   of the inhabitant of a data family, stated equal to the spine. *)
val alternative :
  subject:string option -> branch -> (string * pat) list ->
  (pat * pat) list -> alternative

(* What a rule states after its family atom: the negated atom, the atom
   implying a formula, or the atom implying [$True]. *)
type consequent =
  | Negation
  | Implication of coqterm
  | Nothing

(* The consequent of the generic inverse over [alternatives]: their
   disjunction, or [Negation] with no alternative. *)
val inverse_consequent : alternative list -> consequent

(* [pattern_consequent ~premises alternatives] is the consequent of a rule
   at a pattern whose antecedent states [premises]: the conjuncts that are
   not among [premises], those common to every alternative conjoined before
   their disjunction; [Negation] with no alternative and [Nothing] where it
   states nothing. *)
val pattern_consequent :
  premises:coqterm list -> alternative list -> consequent

(* [rule ~outer ~atom consequent] is the rule whose antecedent is [outer],
   applied to what follows its last premise, and the family atom [atom]:
   [outer (~ atom)], [outer (atom => c)] or [outer (atom => $True)]. *)
val rule :
  outer:(coqterm -> coqterm) -> atom:coqterm -> consequent -> coqterm

(* [size fm] is the number of nodes of [fm], as [Coqterms.term_size] counts
   them. *)
val size : coqterm -> int

(* The polarity in which a formula is clausified: [Positive] for one that is
   asserted, and [Negative] for one that is denied. *)
type polarity = Positive | Negative

(* A product of two counts, saturating at the cap of [clause_estimate]. *)
val saturating_mul : int -> int -> int

(* [clause_estimate polarity fm] estimates the clauses and the literal
   occurrences of the clausal normal form of [fm] at [polarity], as
   [(clauses, literals)], in time linear in [fm]; both saturate at a cap.
   [None] where [fm] is not a first-order formula of the translation. *)
val clause_estimate : polarity -> coqterm -> (int * int) option

(* [simplifies ~targets br solved residual] is whether the match [Match
   (solved, residual)] of [br] at [targets] states the branch in fewer terms
   than the generic branch at the same indices: it solves a field, or leaves
   fewer nontrivial residual equations than the generic branch has. *)
val simplifies :
  targets:pat list -> branch -> (string * pat) list -> (pat * pat) list ->
  bool

(* The bounds of a local fact: the survivors of a full record, the layers
   of the fact, the first included, its size, and its clause estimate, with
   no allowance where [ll_clauses] is [None]. *)
type local_limits = {
  ll_survivors : int;
  ll_layers : int;
  ll_size : int;
  ll_clauses : int option;
}

(* A layer of a local fact: its node, the translation's own; its targets;
   the number of constructors of its family; the formulas that the problem
   states otherwise; the survivors' alternatives, in constructor order, each
   with whether its match [simplifies]; and what every trial used. *)
type 'n layer = {
  ly_node : 'n;
  ly_targets : pat list;
  ly_constructors : int;
  ly_stated : coqterm list;
  ly_survivors : (alternative * bool) list;
  ly_used : used list;
}

(* What the translation offers at a recursive entry: its layer; no layer,
   where the family of the entry has no template; or nothing, where the work
   of the layer is refused, which stops the chain. *)
type 'n offer =
  | Layer of 'n layer
  | No_layer
  | Refused

(* The local fact of a hypothesis, [None] where it has none; the layers it
   states, the first first; and the names of the local equalities that their
   trials consulted, sorted and each once. *)
type 'n local_chain = {
  lc_fact : coqterm option;
  lc_layers : 'n layer list;
  lc_equalities : string list;
}

(* [local_fact limits ~finite ~ctor_inductive ~local_eqs offer root] is the
   fact a hypothesis states at its first layer [root], with the layers of
   its chain that [offer] gives below a single survivor, at its recursive
   entries that descend; [local_eqs] are the local equalities its layers
   were matched with.  A fact is within [limits], and never partial. *)
val local_fact :
  local_limits -> finite:(string -> bool) ->
  ctor_inductive:(string -> string) -> local_eqs:local_equalities ->
  ('n -> recursive_entry -> 'n offer) -> 'n layer -> 'n local_chain

(* The bounds of a walk of a cover: the depth of the constructor layers
   above a variable split; the charge of the family in size and in clauses,
   [None] where the clause allowance is unknown, which admits no split; and
   the work of the walk. *)
type limits = {
  lm_depth : int;
  lm_size : int;
  lm_clauses : int option;
  lm_work : int;
}

(* The visit of a node: the variables that a surviving branch demands a
   split of; the size and the clause estimate of the node's candidate rule;
   and the candidate, the oracle's own. *)
type 'c visit = {
  vs_demands : string list;
  vs_size : int;
  vs_clauses : int option;
  vs_candidate : 'c;
}

(* A child of a split: the work of building it, counted without building
   anything, and the builder, which gives [None] where its constructor term
   is not represented by a constructor pattern, which forbids the split. *)
type 'n child = {
  ch_work : int;
  ch_build : unit -> 'n option;
}

(* The translation's side of a walk over nodes ['n] with candidates ['c]:
   the target patterns of a node, the work of visiting it, its visit, and
   the children of a split of a node at a variable, one per constructor in
   declaration order, lazily, or [None] where the variable cannot be
   split. *)
type ('n, 'c) cover_oracle = {
  co_targets : 'n -> pat list;
  co_work : 'n -> int;
  co_visit : 'n -> 'c visit;
  co_split : 'n -> string -> 'n child Seq.t option;
}

(* A leaf of a cover: its ordinal, from one in breadth-first order; its
   target patterns; and its visit, [None] for the root, which has no
   candidate. *)
type 'c leaf = {
  lf_ordinal : int;
  lf_targets : pat list;
  lf_visit : 'c visit option;
}

(* A cover: its leaves in ordinal order. *)
type 'c cover = { cv_leaves : 'c leaf list }

(* [visit_work tm ~local_eqs ~targets] is the work of matching every branch
   of [tm] at [targets] and assembling its alternative, in visited term
   nodes, the targets counted at their unfolding by the replacements of
   [local_eqs]. *)
val visit_work :
  template -> local_eqs:local_equalities -> targets:pat list -> int

(* [walk_cover limits oracle root] is the cover grown from [root],
   breadth-first, by atomic splits within [limits].  No leaf is partial. *)
val walk_cover : limits -> ('n, 'c) cover_oracle -> 'n -> 'c cover

(* The candidate rule of a leaf: the leaf's variables, as the antecedent
   states them; the constructors eliminated, and the fields solved beyond
   the simplified generic inverse; the occurrences of the mutual block in
   the survivors; whether the rule states nothing; whether its node or one
   above it added an axiom that the template does not deliver; and the
   rule, a closed formula. *)
type candidate = {
  cd_variables : formal list;
  cd_eliminated : int;
  cd_solved : int;
  cd_recursive : recursive_entry list;
  cd_states_nothing : bool;
  cd_side : bool;
  cd_rule : coqterm;
}

(* [emission ~finite ~ctor_inductive ~targets c] is whether the rule of the
   candidate [c] at [targets] is emitted: it is not side, it simplifies the
   generic inverse, it states something, and every occurrence of the block
   in it is known, at the same parameters, of a finite family, and descends
   from the targets. *)
val emission :
  finite:(string -> bool) -> ctor_inductive:(string -> string) ->
  targets:pat list -> candidate -> bool

(* [cv] with an injective renaming to fresh names of every variable name in
   it, bound or free. *)
val refresh_cover : candidate cover -> candidate cover
