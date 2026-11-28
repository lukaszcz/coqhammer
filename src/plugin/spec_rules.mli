(* The first-order pattern language of constructor indices, the record of an
   inductive family's translated inverse, and the bounded structural matcher
   that compares a constructor's index patterns with target patterns. *)

open Coqterms

(* A pattern is read once from a typed term, so which arguments of a
   constructor are parameters, informative fields or proofs is recorded when
   it is built and never recomputed from a first-order term. *)
type pat =
  | PVar of string
  (* a variable: on the pattern side a field of the constructor, which may be
     solved, or else rigid; on the target side a variable that may be split,
     and rigid *)
  | PCtor of string * coqterm list * pat list
  (* a constructor of a data inductive; its translated, retained parameters;
     its informative fields in order, proof fields skipped.  The
     translation of an application drops a proof argument that it converts
     to [$Proof], such as a variable, and keeps one that is a constant or a
     lemma application; an application with a proof argument that the
     translation keeps is a [PStuck].  A constructor of a coinductive type
     is one too, so a caller that needs a well-founded order on patterns
     must ask for the inductive's finiteness *)
  | PStuck of coqterm
  (* any other term, translated; compared by identity only *)

(* The translated terms in a pattern, the parameters of a [PCtor] and the
   term of a [PStuck], are first-order: they bind no variable.  [subst_pat]
   relies on it, as do the syntactic comparisons of [match_indices]:
   [substvar] renames the binders of a term it substitutes in, which would
   make the result differ from the same term written elsewhere. *)

(* The translated term of a pattern: [PCtor (d, qs, fs)] is [d] applied to
   [qs] and then to the terms of [fs], the spine of the translation of the
   constructor application the pattern is read from. *)
val term_of_pat : pat -> coqterm

(* [subst_pat y p q] replaces the field [y] by the pattern [p] in [q]: a
   [PVar y] by [p] itself, and an occurrence of [y] in a translated term (a
   parameter or a stuck term) by [term_of_pat p], with [substvar].  It is how
   a solution of the matcher is applied to a pattern. *)
val subst_pat : string -> pat -> pat -> pat

type item =
  | Field of string * coqterm
  (* an informative field and its translated guard *)
  | Payload of coqterm
  (* a proof field, as its translated proposition *)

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
  br_recursive : (string * string option * pat list option) list;
  (* each field whose translated guard is the typing atom of a family of
     the inductive's mutual block, and each payload whose translated
     proposition is the atom of one, in telescope order: the family, the
     subject field if informative, the index patterns, read off the
     arguments of the atom.  A field whose guard is expanded has none.  The
     retained arguments of the atom are attributed to the arguments of the
     type by their count: where every proof argument is dropped, or every
     one kept (see [PCtor]).  The patterns are [None] where a proof argument
     that the translation keeps stands among the arguments beside one that
     it drops, so that the retained arguments cannot be attributed; a
     caller that needs the indices treats such an occurrence as one it
     knows nothing of.  A coinductive family has its entries too, so a
     caller that needs well-foundedness must ask for the inductive's
     finiteness *)
  br_computed : (string * string list) list;
  (* each informative field whose type, as the telescope states it, is a
     function applied to arguments that mention earlier informative fields,
     and whose translated guard holds, anywhere in it, a typing atom whose
     type argument mentions one of those fields, in telescope order, with
     the fields that the arguments and the type argument of such an atom
     both mention: a function is an abstraction, a fixpoint or a constant
     defined by a value other than an inductive type.  A guard that the
     translation computed away, such as the expansion of an enumeration,
     holds no such atom, and its field is not recorded.  At a solution of
     one of those fields the guard holds the type uncomputed
     ([weaker_guards]) *)
}

(* A variable of the outer part of an inverse, as the inverse states it. *)
type formal =
  | Informative of string * coqterm option
  (* an informative variable, bound, with its translated guard, or [None]
     where the inverse omits it (Hammer InversionGuardOmission) *)
  | Proof of string * coqterm
  (* a variable whose type is a proposition: its translated proposition, a
     premise of the inverse, in which the variable is substituted by its
     proof cast and so occurs nowhere; under Hammer ClosureGuards the inverse
     binds it instead, and the term is its translated guard *)

(* The generic inverse of a family at one instance of its parameters, kept in
   pieces. *)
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

(* [refresh_template tm] is [tm] with fresh names for its binders: the
   parameters, the index formals, the subject and the fields of every branch,
   drawn with [refresh_varname] in that order.  The names are replaced
   consistently by one simultaneous [dsubst] in the guards, the payloads, the
   spines, the atom and the terms of the patterns, which also refreshes the
   binders it meets inside them, as [substvar] does; the translated terms of
   the patterns are first-order, so there it only renames.  A name that the
   template does not bind, such as a variable of the context of a template at
   actual parameters, is left as it is.  A template is used as built once,
   and every further formula takes it through this function, so that no two
   formulas share a binder name. *)
val refresh_template : template -> template

(* The pattern in the form of the diagnostics: [PVar x], [PCtor(d; q1, ...;
   f1, ...)] with the fields printed in turn, and [PStuck(t)], the terms as
   [string_of_coqterm] prints them. *)
val string_of_pat : pat -> string

type outcome =
  | Clash
  (* two distinct constructors of one data inductive meet: the branch is
     impossible at the targets *)
  | Match of (string * pat) list * (pat * pat) list
  (* the solved fields with their solutions, and the residual equations;
     [match_indices] gives their order and the orientation of each
     residual *)

(* What a trial of one branch rests on besides the family's inverse: the
   names of the local equalities it consulted, in the order of first use and
   each once, and whether it decomposed a constructor with a field whose type
   depends on an earlier field, whose injectivity holds by [eq_rect_eq]. *)
type used = { local_eqs : string list; dependent_injectivity : bool }

(* [match_indices ~dependent_ctor ~ctor_inductive ~local_eqs ~targets br]
   compares the targets with [br.br_indices], position by position from the
   left.

   Inputs.  There is one target per index.  The fields of [br] are the names
   of its [Field] items, and they are fresh: none occurs free in a target or
   in a side of a local equality.  Both are checked on every call, and a
   violation raises [Hammer_errors.HammerError].  A [PVar] on the pattern
   side that is not a field is rigid, as the targets are.  The caller reads
   the callbacks from the declarations: [ctor_inductive d] is the inductive
   of the constructor [d], and must answer for every constructor name in the
   targets, the patterns and the local equalities; [dependent_ctor d] says
   whether [d] has a field whose type depends on an earlier field.
   [local_eqs] lists unconditional equalities [(name, lhs, rhs)].

   Rules.  At a pair (target, pattern):

   - a pattern equal to its target is deleted; two patterns of one shape are
     compared as patterns, a constructor or a variable against a stuck term
     by their terms;
   - a pattern [PVar y] of a field solves [y := target], unconditionally;
   - two constructors of one inductive, as [ctor_inductive] reads it, clash
     if they differ.  Equal constructors are decomposed, their fields
     compared pairwise in place of the pair, when they have as many fields
     and each pair of their parameters is either syntactically equal or the
     two sides, in either orientation, of a local equality; [dependent_ctor
     d] then marks the use of dependent injectivity.  Otherwise the pair is
     a residual: equality of parameters is never inferred from equality of
     the constructor terms;
   - a stuck target against a constructor pattern is replaced by a
     constructor that a local equality gives it, if there is one;
   - a pair whose pattern side holds no field compares two rigid patterns,
     and the rules apply to it up to orientation: a constructor target
     against a variable or a stuck pattern is the pair with its sides
     exchanged, so that the rule above applies to a stuck pattern;
   - any other pair is a residual, including a rigid variable against a
     constructor and two constructors of different inductives.

   Replacements.  A stuck term is replaced by the constructor of the first
   local equality between its term and a constructor, whichever the side.
   This applies to every stuck term that is a side of a supplied equality,
   so the caller chooses which ones the matcher may use.  A stuck term that
   its replacement holds again, directly or through the replacements of the
   stuck terms in it, is not replaced: such an equality is contradictory for
   data inductives, and replacing along it would not end.

   Solutions.  Each solution is applied with [subst_pat] to the pairs not
   yet compared and to the residuals.  A residual it changes is compared
   again right after it, before the pairs not yet compared; a residual it
   leaves alone stays as it is.  A solution holds no field, so the
   solutions may be applied in any order.

   Pairs met again.  A pair equal to one compared before is dropped without
   a comparison: its clash is flagged, its equalities are recorded and its
   residuals are kept already.  So each residual is kept once: [(n, n, n)]
   at [(i, j, j)] solves [n := i] and leaves [j = i].

   Orientation and order.  A residual is the pair that is kept, as
   [(target, pattern)], and a pair with its sides exchanged is kept so: a
   constructor stands second against a variable or a stuck term that holds
   no field, as in [k = d(...)].  Two variables, two stuck terms, a variable
   and a stuck term, or two constructors keep the orientation of their
   pair: [(n, n)] at [(i, j)] solves [n := i] and leaves [j = i].  The
   solutions are in solving order, and the residuals in the order of their
   last comparison.

   Local equalities.  [used.local_eqs] holds each equality that replaced a
   stuck term or identified the parameters of a decomposed pair, in the
   order of first use and once; one met by a parameter identification that
   ends in a residual is not recorded.  The walk goes on past a clash, so a
   trial that clashes records every equality that the whole walk uses.

   Order of the positions.  Permuting the positions, by one permutation of
   the targets and the indices, changes the result in the order of the
   lists, in the orientation of residuals, and in the solution of a field
   that more than one target meets as a bare variable: the first of them
   solves it, and each of the others is compared with that one.  Where no
   field meets more than two targets, the two results use the same
   equalities and agree on a clash, and their equations, the solutions and
   the residuals, imply each other together with those equalities.  Where
   a field meets three or more, only the comparisons with the first are
   made, so the outcome can depend on which comes first: with [e : k = O],
   [(n, n, n)] at [(k, k', S m)] clashes through [e], and at
   [(k', k, S m)] leaves [k = k'] and [k' = S m].  Comparing the targets
   pairwise would be a search.

   Bound.  The matcher performs no reduction and no search, and it compares
   each pair at most once.  A pair whose sides are exchanged holds no
   field, nor does any pair it leads to, so a solution is a sub-pattern of
   a target or of a side of a local equality.  The sides of the pairs met
   are sub-patterns of the targets, of the sides of the local equalities,
   and of the indices with the solutions found so far substituted: a
   decomposition steps into fields, an exchange swaps the sides, a
   replacement gives a side of a local equality, and a solution substitutes
   in the pattern sides.  With [f] fields there are at most [s] such
   sub-patterns, [s] the number of nodes of the targets and of the sides of
   the local equalities plus [f + 1] times that of the indices, so at most
   [s * s] comparisons, however long the chains of replacements.  A
   comparison pushes at most as many pairs as a constructor has fields, and
   a solution pushes again at most the residuals, so the pairs met are
   polynomially many too.  A side of a pair is no larger than a target, a
   side of a local equality, or an index with each field replaced by the
   largest of these.  A step walks its pair for the identity test, once
   more per pair compared that shares its hash, and once per field and per
   local equality; a solution walks the pairs and residuals it is
   substituted in.  So the whole is polynomial in the inputs. *)
val match_indices :
  dependent_ctor:(string -> bool) ->
  ctor_inductive:(string -> string) ->
  local_eqs:(string * pat * pat) list ->
  targets:pat list -> branch -> outcome * used

(* An alternative of a rule: the disjunct a constructor contributes, kept in
   pieces.  [alt_links] are the witnesses and the conjuncts of its fields and
   payloads, in telescope order; a witness binds the links after it and the
   equations.  [alt_equations] are its equations, stated after the links. *)
type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
}

(* [alternative ~subject br solved residual] is the alternative of the branch
   [br] at the match [Match (solved, residual)] of [match_indices], with
   [subject] the variable of the inhabitant of a data family.  The terms of
   the solutions, by [term_of_pat], are substituted for the solved fields in
   the guards, the payloads and the spine, all at once, by [dsubst], which
   avoids capture by renaming every binder of a term it substitutes in; a
   term that mentions no solved field is left as it is.  Each unsolved field
   is a witness, in telescope order, followed by its guard; a solved field
   has no witness, and its guard, at its solution, stands in its place.  A
   payload is a conjunct in its place.  The equations are the residuals,
   [term_of_pat target = term_of_pat pattern], in the reverse of their order
   in [residual], and then, with a subject, the equation of the subject with
   the spine.  A conjunct that the substitution turns into an equation of
   two equal terms is dropped, and so is a residual of two equal terms.  The
   same witnesses serve all conjuncts.  The residuals are taken as given,
   with no substitution.  As [match_indices] gives them, a solution holds no
   field and the residuals are at the solution: a solution that mentions a
   field of [br], which a witness would capture, and a residual that
   mentions a solved field, which would stay free, raise
   [Hammer_errors.HammerError].

   The match that states every index equation, [Match ([], List.combine
   targets br.br_indices)], gives the alternative of the unsimplified
   inverse: the equations of the last position first.  At the index formals
   of a template, which no pattern mentions, with nothing solved,
   [match_indices] gives that match, its residuals in the order of the
   positions, so its alternative is that one.  A branch with a subject and
   no spine has no equation of the subject; one with a spine and no subject
   raises [Hammer_errors.HammerError]. *)
val alternative :
  subject:string option -> branch -> (string * pat) list ->
  (pat * pat) list -> alternative

(* The formula of an alternative: the links nested to the right, a witness
   [? [y : $Any]: f] over what follows it and a conjunct [c & f], over the
   conjunction of the equations nested to the right, or [$True] when there
   is none. *)
val formula_of_alternative : alternative -> coqterm

(* The conjuncts shared by all of [alternatives], links and equations, that
   mention no witness of any of them, in their order in the first, each
   once; none for fewer than two alternatives.  Such a conjunct holds in
   every alternative whatever its witnesses, so it may stand outside their
   disjunction. *)
val shared_conjuncts : alternative list -> coqterm list

(* [rule ~outer ~atom ~hoist alternatives] is the rule whose antecedent is
   [outer], applied to what follows its last premise, and the family atom
   [atom]: [outer (atom => a1 | ... | an)], the alternatives disjoined to
   the right.  With [hoist], the [shared_conjuncts] of the alternatives are
   removed from each of them, every occurrence, and conjoined before their
   disjunction: [outer (atom => c1 & ... & (a1 | ... | an))].  With no
   alternative it is the negated atom under the antecedent, [outer (~
   atom)]: the caller gives no alternative only when every constructor of
   the family clashes with the targets. *)
val rule :
  outer:(coqterm -> coqterm) -> atom:coqterm -> hoist:bool ->
  alternative list -> coqterm

(* [weaker_guards br solved] are the fields of [br.br_computed] whose type
   mentions a field of [solved], in telescope order: the fields whose guard
   an alternative at [solved] states at a type that might compute at the
   solution, as [T n] might at [n := S k], and that the alternative keeps
   uncomputed, a guard weaker than the one at the computed type. *)
val weaker_guards : branch -> (string * pat) list -> string list
