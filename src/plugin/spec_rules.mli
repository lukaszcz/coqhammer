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
     its informative fields in order, proof fields skipped *)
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
  br_recursive : (string * string option * pat list) list;
  (* each field or payload typed in a family of the inductive's mutual block:
     the family, the subject field if informative, the index patterns *)
}

(* The generic inverse of a family at one instance of its parameters, kept in
   pieces. *)
type template = {
  tm_params : (string * coqterm) list;
  (* the formal parameters with their guards; empty at actual parameters *)
  tm_formals : (string * coqterm) list;
  (* the informative index formals with their guards *)
  tm_subject : string option;
  (* the variable of the inhabitant, for a data family *)
  tm_atom : coqterm;
  (* the family atom over the formals and the subject *)
  tm_branches : branch list;
}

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
