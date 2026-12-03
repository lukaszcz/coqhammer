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

(* An occurrence of the inductive's mutual block in a branch: a field or a
   payload whose type, as the telescope declares it, names a family of the
   block, or whose translated guard is the typing atom of one, or its
   translated proposition the atom of one.

   The occurrence is known where its translation is that atom, the declared
   type is an application of the atom's family, and the retained arguments
   of the atom are attributed to the arguments of the declared type by
   their count: where every proof argument is dropped, or every one kept
   (see [PCtor]).  [re_indices] are then the index patterns, read off the
   arguments of the atom.  It is one that nothing is known of, with
   [re_indices = None] and [re_same_params = false], where a proof argument
   that the translation keeps stands among the arguments beside one that it
   drops, so that the retained arguments cannot be attributed; where the
   declared type is not an application of the family of the atom, such as a
   [let] that the translation turned into the atom; where it is not decided
   which of the arguments are informative; and where the translation is no
   such atom: the family is under a binder ([forall y, R y x -> accn R y],
   [nat -> fan A n]), nested in another type ([list rose]), the argument of
   a definition ([id (evi n)]), in a type that the translation lifts
   ([forall k, fan A k], whose guard is the typing atom of a lifted type)
   or in a guard that it expands, or a cast payload ([(evc n : Prop)]).  A
   caller that needs the indices treats such an occurrence as one it knows
   nothing of.

   The occurrence is at the same parameters ([re_same_params]) when it is
   known and its parameter arguments are, position by position, the
   parameters of the branch's own family instance, syntactically up to the
   names of bound variables, as the telescope and the constructor's
   conclusion state them at the instance of the template: the formals of
   the declaration's parameters, or the actual parameters of a template at
   actual parameters.  A proof argument is
   compared as any other, whether the translation drops it or keeps it,
   since a proof that it keeps stands in the spine.  A sibling in the
   mutual block has as many parameters as the family, and an occurrence of
   a sibling is at the same parameters when its parameters are those of the
   instance: the template of the sibling at that instance is the one that
   applies to it.  A non-uniform parameter at another argument, as
   [nest (A * A)] in a branch of [nest A], is not at the same parameters.

   The declared type is read as it stands, outside the types of the proofs
   that replace its proof variables, which the translation erases; nothing
   is unfolded.  So an occurrence that only the unfolding of a definition
   whose name is no family of the block shows is not seen; a declaration
   that Rocq admits has none, since a definition is declared before the
   block and its value cannot name a family of it.  What is not seen bears
   on the termination of proof search only, never on soundness: a rule
   that states an occurrence is a consequence of the generic inverse
   whatever the occurrence.  A coinductive family has its entries too, so
   a caller that needs well-foundedness must ask for the inductive's
   finiteness. *)
type recursive_entry = {
  re_family : string;
  (* the family of the occurrence *)
  re_subject : string option;
  (* the field, for a field, and [None] for a payload *)
  re_same_params : bool;
  re_indices : pat list option;
  (* the patterns of the informative index positions, with the earlier
     informative fields as variables *)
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

(* The pieces of a branch can mention the informative index formals of its
   template, though no index of a constructor does.  The translation applies
   a lifted symbol, such as the [$_lam_] of an abstraction or the [$_type_]
   of a product, to each variable of the context that its term mentions or
   that the type of a later variable of the context mentions
   ([Coqterms.get_fvars]).  A branch is translated in the context of the
   template's variables, and the type of the subject mentions every formal,
   so a lifted symbol of a guard, a payload, an index or the spine is
   applied to the informative index formals whether its term uses them or
   not.  So the index of [fnd : forall f, fni f -> fni (fun x => S (f x))]
   is [PStuck($_lam_ @ i @ f)] at the formal [i], and a field of type
   [forall m, m < n -> nat] has the guard [$HasType(y, $_type_ @ i @ n)].
   The formulas are sound: the axioms of a lifted symbol quantify over
   every argument.  The subject itself occurs in no piece, since no term of
   a branch and no type of a field mentions it, and neither does a proof
   formal, which the translation drops from every application.  A formula
   assembled from a branch at targets other than the formals, by
   [match_indices], [alternative] and [rule], has the formals free in it
   unless the targets are put in their place in every piece first
   ([branch_at_targets]). *)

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

(* The name of a variable of the outer part. *)
val formal_name : formal -> string

(* [branch_at_targets tm ~targets br] is the branch [br] of the template
   [tm] with the targets in the place of the informative index formals of
   [tm], one target per formal, in order.  The terms of the targets, by
   [term_of_pat], are substituted for the formals in the guards, the
   payloads and the spine, all at once, by [dsubst], which avoids capture
   by renaming every binder of a term it substitutes in; and the targets
   are substituted for the formals in the index patterns and in the
   patterns of the recursive entries, as [subst_pat] substitutes, all at
   once.  A term that mentions no formal is left as it is.  The names of
   the fields are kept, in the telescope, in the recursive entries and in
   [br_computed].  A caller that matches [br] at targets of its own
   ([match_indices]) and assembles the alternative ([alternative]) takes
   the branch through this function first, so that no formal is free in
   the formula ([template]).  The parameter formals of [tm] are kept: a
   caller that puts the template at parameters of other names, as at a node
   of a cover, takes it through [template_at_targets].

   Inputs.  There is one target per informative index formal, and no field
   of [br] occurs free in a target, as [match_indices] requires.  Both are
   checked, and a violation raises [Hammer_errors.HammerError].

   The atom of the family at the targets is the caller's, which [rule]
   takes apart from the alternatives: a branch holds no atom, and the atom
   that a rule states is not always the template's, as the typing atom of a
   hypothesis, translated as it stands, is not; [tm.tm_atom] at the targets
   is the same substitution applied to it.  The subject of [tm] occurs in
   no piece of a branch ([template]), and the caller names its own subject
   to [alternative]. *)
val branch_at_targets : template -> targets:pat list -> branch -> branch

(* [template_at_targets tm ~params ~variables ~targets] is the template
   [tm] at a node of its own: at the parameters [params], one name per
   parameter formal of [tm], in order, and at the targets, one per
   informative index formal, over the variables [variables], whatever names
   [tm] binds.  The names of [params] and the terms of the targets are
   substituted for the parameter formals and the informative index formals
   all at once, by the substitution of [branch_at_targets]: in the guards
   and the premises of the parameter formals, which take the names of
   [params], in the premises of the proof formals, in the atom and in every
   branch.  The informative index formals are replaced by [variables],
   given with what the caller states of them, and the proof formals follow
   them; the subject is kept.  So the antecedent and the atom of a rule at
   the node are read off the result as the generic inverse reads them off
   [tm], and a rule assembled from it binds every variable it mentions where
   the guards of [variables] mention only the names of [params] and of
   [variables], and the targets only those of [variables], as the node's
   own do.

   Inputs.  There is one name per parameter formal and one target per
   informative index formal; no field of a branch occurs in a target; and
   no field is named as one of [params] or of [variables], which the
   substitution would otherwise confuse with it.  Each is checked, and a
   violation raises [Hammer_errors.HammerError]. *)
val template_at_targets :
  template -> params:string list -> variables:formal list ->
  targets:pat list -> template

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

(* Local equalities prepared for the matcher ([match_indices]).  A caller
   prepares the equalities it has once and passes them to every match. *)
type local_equalities

(* [prepare_local_equalities eqs] prepares the unconditional equalities
   [eqs], [(name, lhs, rhs)] in the order of the caller: the terms of their
   sides, the replacement of each stuck term that has one, as the matcher
   states it below, the equality of each pair of terms, and the unfolded
   size of each stuck term that has a replacement, each looked up by term
   in a hash table.  The replacement of a term is given by the first
   equality between it and a constructor, whichever the side, and is
   dropped where it can lead back to the term; the equality of two terms
   is the first whose sides they are, in either orientation.  The cycles
   are found by a search from each term that has a replacement, which
   visits each stuck term once, so the whole is at most quadratic in the
   total size of their sides.  The fields of a
   branch are not known here; [match_indices] checks the sides of an
   equality it consults. *)
val prepare_local_equalities : (string * pat * pat) list -> local_equalities

(* No local equality: the value of a caller that has none. *)
val no_local_equalities : local_equalities

(* [unfolded_size eqs p] is the number of nodes of the pattern [p] at its
   unfolding by the replacements of [eqs]: a variable is one node, a
   constructor one besides its parameters, counted by [size], and its
   fields, a stuck term that has a replacement the unfolded size of its
   replacement, and any other stuck term its [size].  The unfolding is
   finite, since no replacement leads back to the term it replaces, and
   the unfolded size of each stuck term is computed once, when [eqs] is
   prepared; a shared unfolding, such as that of [k1] with [k1 = (k2,
   k2)], [k2 = (k3, k3)], ..., grows exponentially, so the counts saturate
   at [clause_estimate_cap].  With [no_local_equalities] it is the size of
   [p] as written. *)
val unfolded_size : local_equalities -> pat -> int

(* [unfolded_pattern eqs p] is the pattern [p] at the unfolding that
   [unfolded_size] counts: each stuck term that is a pattern itself and has
   a replacement replaced by its replacement, recursively, in a field of a
   constructor too, and every other stuck term, those inside a translated
   term included, as it is.  The two are one traversal, so below the cap
   [unfolded_size no_local_equalities] of the result, its size as written,
   is [unfolded_size eqs p].  The unfolding of a
   stuck term is built once, at its first use, and shared by its later
   uses, so a caller unfolds only a pattern whose unfolded size it has
   charged: a walk of the result visits it whole. *)
val unfolded_pattern : local_equalities -> pat -> pat

(* [match_indices ~dependent_ctor ~ctor_inductive ~local_eqs ~targets br]
   compares the targets with [br.br_indices], position by position from the
   left.

   Inputs.  There is one target per index.  The fields of [br] are the names
   of its [Field] items, and they are fresh: none occurs free in a target or
   in a side of a local equality.  The targets are checked on every call,
   and the two sides of a local equality each time the matcher consults it,
   for a replacement or for an identification of parameters; a violation
   raises [Hammer_errors.HammerError].  An equality that is not consulted
   is not read.  A [PVar] on the pattern side that is not a field is rigid,
   as the targets are, and a pattern may mention a variable of a target, as
   the pieces of a template mention its index formals ([template]).  The
   caller reads the callbacks from the declarations: [ctor_inductive d] is
   the inductive of the constructor [d], and must answer for every
   constructor name in the targets, the patterns and the local equalities;
   [dependent_ctor d] says whether [d] has a field whose type depends on an
   earlier field.
   [local_eqs] are unconditional equalities [(name, lhs, rhs)], prepared
   ([prepare_local_equalities]).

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
   more per pair compared that shares its hash, and once per field; a
   replacement and an identification of parameters look a term or a pair
   up in a table of [local_eqs] and walk the sides of the equality found
   once per field, so no step depends on the number of local equalities.
   A solution walks the pairs and residuals it is substituted in.  So the
   whole is polynomial in the inputs. *)
val match_indices :
  dependent_ctor:(string -> bool) ->
  ctor_inductive:(string -> string) ->
  local_eqs:local_equalities ->
  targets:pat list -> branch -> outcome * used

(* The names of the local equalities that the trials [used] consulted, those
   that clash included, sorted by [String.compare] and each once: the
   equalities that a fact drawn from those trials rests on. *)
val consulted_equalities : used list -> string list

(* An alternative of a rule: the disjunct a constructor contributes, kept in
   pieces.  [alt_links] are the witnesses and the conjuncts of its fields and
   payloads, in telescope order; a witness binds the links after it and the
   equations.  [alt_equations] are its equations, stated after the links.
   [alt_recursive] are the recursive entries of its branch at the match:
   what the conjuncts that they stand for state of the mutual block. *)
type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
  alt_recursive : recursive_entry list;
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
   same witnesses serve all conjuncts.  The recursive entries are those of
   [br] with the solutions substituted in their index patterns, as
   [subst_pat] substitutes, all at once, and in the terms of the patterns by
   the substitution of the guards.  The residuals are taken as given,
   with no substitution.  As [match_indices] gives them, a solution holds no
   field and the residuals are at the solution: a solution that mentions a
   field of [br], which a witness would capture, and a residual that
   mentions a solved field, which would stay free, raise
   [Hammer_errors.HammerError].

   The match that states every index equation, [Match ([], List.combine
   targets br.br_indices)], gives the alternative of the unsimplified
   inverse: the equations of the last position first.  At the index formals
   of a template, distinct rigid variables, [match_indices] solves a bare
   field by the formal of its first position and keeps every other pair as
   a residual.  A pattern can mention the formals inside its translated
   terms ([template]), but none is a bare formal, and the matcher compares
   a translated term only as a whole, with the term of the other side, so
   a formal inside a pattern changes no step.  Where nothing is solved, it
   gives that match, its residuals in the order of the positions, and its
   alternative is that one.  A branch with a subject and no spine has no
   equation of the subject; one with a spine and no subject raises
   [Hammer_errors.HammerError]. *)
val alternative :
  subject:string option -> branch -> (string * pat) list ->
  (pat * pat) list -> alternative

(* The formula of an alternative: the links nested to the right, a witness
   [? [y : $Any]: f] over what follows it and a conjunct [c & f], over the
   conjunction of the equations nested to the right, or [$True] when there
   is none. *)
val formula_of_alternative : alternative -> coqterm

(* The conjuncts common to all of [alternatives], links and equations, that
   mention no witness of any of them, in their order in the first, each
   once; none for no alternative.  Such a conjunct holds in every
   alternative whatever its witnesses, so it holds wherever one of them
   does. *)
val common_conjuncts : alternative list -> coqterm list

(* The [common_conjuncts] of [alternatives], and none for fewer than two:
   the conjuncts that may stand outside their disjunction. *)
val shared_conjuncts : alternative list -> coqterm list

(* What a rule states after its family atom: [Negation], the negated atom,
   where no alternative is left, which the caller gives only when every
   constructor of the family clashes with the targets; [Implication c],
   the atom implies [c]; and [Nothing], the atom implies [$True], a rule
   that states nothing. *)
type consequent =
  | Negation
  | Implication of coqterm
  | Nothing

(* The consequent of the generic inverse over [alternatives]: the
   alternatives as [formula_of_alternative] states them, disjoined to the
   right, [a1 | ... | an], or [Negation] with no alternative. *)
val inverse_consequent : alternative list -> consequent

(* [pattern_consequent ~premises alternatives] is the consequent of a rule
   at a pattern over [alternatives], whose antecedent states [premises], or
   [Negation] with no alternative.  The conjuncts of the alternatives,
   links and equations, that are among [premises] are removed from them,
   every occurrence, since the antecedent states them; then their
   [shared_conjuncts] are removed from each, every occurrence, and
   conjoined before their disjunction, [c1 & ... & (a1 | ... | an)].  An
   alternative states its links and its equations without the [$True] of
   [formula_of_alternative]: a witness over nothing left states nothing,
   and so does an alternative with nothing left.  Where one alternative
   states nothing, the disjunction holds and is left out: the consequent is
   the shared conjuncts alone, or [Nothing] where there is none. *)
val pattern_consequent :
  premises:coqterm list -> alternative list -> consequent

(* [rule ~outer ~atom consequent] is the rule whose antecedent is [outer],
   applied to what follows its last premise, and the family atom [atom]:
   [outer (~ atom)], [outer (atom => c)] or [outer (atom => $True)]. *)
val rule :
  outer:(coqterm -> coqterm) -> atom:coqterm -> consequent -> coqterm

(* [weaker_guards br solved] are the fields of [br.br_computed] whose type
   mentions a field of [solved], in telescope order: the fields whose guard
   an alternative at [solved] states at a type that might compute at the
   solution, as [T n] might at [n := S k], and that the alternative keeps
   uncomputed, a guard weaker than the one at the computed type. *)
val weaker_guards : branch -> (string * pat) list -> string list

(* Two measures of a first-order formula as the translation builds it
   ([Coqterms.is_fol]), by which the size of optional output can be set
   beside that of a family's generic inverse: the connectives are the
   applications of the constants [&], [|], [=>], [<=>] to two formulas and
   of [~] to one, a quantifier is a [Quant] over a binder of type [$Any],
   and an equation is an [Equal] of two terms. *)

(* [size fm] is the number of nodes of the tree of [fm], formula and terms,
   as [Coqterms.term_size] counts them: each constructor of [coqterm] counts
   one.  So an atom [p(x, y)], [App (App (Const p, x), y)], counts five, a
   binary connective three besides its two formulas, its two applications
   and its constant, a negation two, a quantifier two, itself and its type
   [$Any], and an equation one besides its terms.  A subterm shared
   physically counts at each of its occurrences, as in the printed formula.
   The time is linear in the result, so the count does not overflow within
   any time a translation can take. *)
val size : coqterm -> int

(* The polarity in which a formula is clausified: [Positive] for one that is
   asserted, as an axiom is, and [Negative] for one that is denied, as the
   conjecture is. *)
type polarity = Positive | Negative

(* The value at which the counts of [clause_estimate] saturate: [max_int / 4].
   A count at the cap stands for every count from the cap up. *)
val clause_estimate_cap : int

(* The sum and the product of two counts from zero to the cap, saturating at
   the cap: a sum or a product whose value exceeds the cap is the cap, and a
   product is checked against the cap before it is computed, so neither
   overflows.  A product with zero is zero. *)
val saturating_add : int -> int -> int
val saturating_mul : int -> int -> int

(* [clause_estimate polarity fm] estimates the clauses and the literal
   occurrences of the clausal normal form of [fm] asserted ([Positive]) or
   denied ([Negative]), as the pair [(clauses, literals)], by distributing
   disjunction over conjunction in the negation normal form of [fm] with
   its quantifiers dropped, which Skolemization leaves as it is: the number
   of clauses of that conjunctive normal form, before any simplification or
   any definition a clausifier might introduce, and the number of literals
   in them.

   The estimate is computed on the formula as it stands, in one walk that
   gives each subformula its estimates in both polarities: the negation
   normal form is never built.  At polarity [Positive]:
   - a literal is [(1, 1)]: an atom, an equation, and their negations.  An
     atom is any term at the position of a formula that is not a
     connective, a quantifier or an equation: a variable, a constant, or an
     application of a variable or of such a constant, its arguments not
     looked at.  [$True] and [$False] are atoms too: the TPTP writer prints
     them as the atoms [p($True)] and [p($False)], which the axioms
     [_HAMMER_COQ_TRUE] and [_HAMMER_COQ_FALSE] decide, so a clausifier
     keeps them as literals and leaves their deletion to the prover.  An
     application of [=] to three arguments, a type and two terms, is an
     atom as well: an equality that stands as a term and is applied, as
     where a template puts [eq A] for a parameter [R] of the family and a
     field states [R x y], which no equation of the translation replaces
     and which the TPTP writer prints as the atom of [=] at three
     arguments;
   - a conjunction adds: [(c, L) & (d, M)] is [(c + d, L + M)];
   - a disjunction multiplies, each clause of one side joined with each of
     the other: [(c, L) | (d, M)] is [(c * d, d * L + c * M)];
   - [a => b] is [~a | b], and [a <=> b] the conjunction of its two
     implications, [(~a | b) & (~b | a)];
   - [~a] is [a] at the other polarity, and a quantifier is its body.
   At [Negative], [~(a & b)] is [~a | ~b], [~(a | b)] is [~a & ~b], [~(a =>
   b)] is [a & ~b], and [~(a <=> b)] is [(a | b) & (~a | ~b)]: one side or
   the other holds, and not both.  It is that conjunction, not the
   disjunction [(a & ~b) | (~a & b)] equivalent to it, since distributing
   the disjunction would count clauses that hold an atom with its negation,
   such as [a | ~a] and [~b | b].  So each subformula is estimated once per
   polarity, and the time is linear in the number of connectives and
   quantifiers of [fm], however deeply its equivalences are nested.  The
   terms of an atom or of an equation and the type of a bound variable are
   not walked.

   Both counts saturate at [clause_estimate_cap]: a sum or a product whose
   value exceeds the cap is the cap, and a product is checked against the
   cap before it is computed, so no count overflows.  Every count is at
   least one, since every formula has a clause and a literal, and a count
   at the cap stays there under any connective.

   [None] where [fm] is not a formula of the language above, which a
   caller must not bound by an estimate: a [Lam], [Case], [Fix], [Let],
   [Cast], [Prod], [IndType] or sort at the position of a formula, which
   [Coqterms.is_fol] rejects; an application whose head is not a variable
   or a constant, which the TPTP writer cannot print as an atom; a logical
   constant, [&], [|], [=>], [<=>], [~], [!], [?] or [=], other than at the
   head of a connective above or of the application of [=] above, such as
   a connective applied to one argument or standing alone.

   The recursion is as deep as the connectives and quantifiers of [fm] are
   nested: one frame per level, as the TPTP writer takes to print it. *)
val clause_estimate : polarity -> coqterm -> (int * int) option

(* The local fact of a hypothesis [h : I p u] of the goal's context: the
   inverse of [I] at the actual parameters [p] and indices [u], stated of [h]
   as a closed formula with no antecedent.  The translation matches each
   branch of the template of [I] at [p] at the patterns of [u] with
   [match_indices], with the unconditional equalities of the context as the
   local equalities, and takes the alternative of each survivor with the
   subject [h] ([alternative]); what is decided from there is below.

   [simplifies ~targets br solved residual] is whether the match [Match
   (solved, residual)] of the branch [br] at [targets] states the branch in
   fewer terms than the generic branch at the same indices before root
   simplification, the match [Match ([], List.combine targets
   br.br_indices)]: it solves a field, which the generic branch states as a
   witness, or it leaves fewer residual equations of two different terms
   than the generic branch has pairs of a target and an index of two
   different terms.  An equation of two equal terms states nothing, and is
   counted on neither side. *)
val simplifies :
  targets:pat list -> branch -> (string * pat) list -> (pat * pat) list ->
  bool

(* The bounds of a local fact: the survivors of a full record, at most
   [ll_survivors]; the layers of the fact, the first included, at most
   [ll_layers]; its size ([size]), at most [ll_size]; and its clause
   estimate ([clause_estimate] at [Positive]), at most [ll_clauses], below
   the cap, with no allowance where [ll_clauses] is [None]. *)
type local_limits = {
  ll_survivors : int;
  ll_layers : int;
  ll_size : int;
  ll_clauses : int option;
}

(* What a hypothesis states: the full fact; the conjuncts common to every
   survivor, with why there is no full fact; or nothing, with why. *)
type local_fact =
  | Full_fact of coqterm
  | Common_fact of string * coqterm
  | No_fact of string

(* A layer of a local fact, as the translation offers it: its node, the
   translation's own; its targets; the number of constructors of its
   family; the formulas that the problem states otherwise, the typings of
   the context's variables that the caller found among the conjuncts; the
   alternatives of the constructors that survive at the targets, in
   constructor order, each with whether its match [simplifies]; and what
   the trials of all the constructors used ([used]), those that clash
   included. *)
type 'n layer = {
  ly_node : 'n;
  ly_targets : pat list;
  ly_constructors : int;
  ly_stated : coqterm list;
  ly_survivors : (alternative * bool) list;
  ly_used : used list;
}

(* What the translation offers at a recursive entry: the layer of the
   entry; no layer, where the family of the entry has no template at the
   parameters of the layer above; or nothing, where the work of the layer
   does not fit in what is left of the work of the hypothesis, which is
   charged before anything is read.  The work of a layer offered, and of
   the first, counts its targets at their unfolding ([visit_work]). *)
type 'n offer =
  | Layer of 'n layer
  | No_layer
  | Refused

(* The local fact of a hypothesis with the layers it states, the first
   first and the others in the order they were attached; the names of the
   local equalities that their trials consulted ([consulted_equalities]),
   the equalities the fact rests on; and why the walk of the chain stopped
   with entries left: "layers", where it holds [ll_layers] layers and
   entries that could have a layer were not visited, which says nothing of
   whether any of them would have had one; "work", "size" or "clauses",
   where a layer was not attached for that bound; or [None] where no entry
   was left. *)
type 'n local_chain = {
  lc_fact : local_fact;
  lc_layers : 'n layer list;
  lc_equalities : string list;
  lc_cut : string option;
}

(* [local_fact limits ~finite ~ctor_inductive ~local_eqs offer root] is the
   record a hypothesis states, at its first layer [root], with the layers of
   its chain that [offer] gives, [local_eqs] the local equalities its
   layers were matched with.

   The record of a layer.  The full record is the consequent of
   [pattern_consequent] with the stated formulas as the premises: the
   conjuncts of the survivors that are not stated, those common to all of
   them hoisted out of their disjunction, [c1 & ... & (a1 | ... | an)];
   [$False] where nothing survives.  It is the record of the layer where
   at most [ll_survivors] constructors survive and the layer simplifies the
   generic inverse at its targets: a constructor clashed (fewer survivors
   than constructors), the family has one constructor, or a survivor
   [simplifies].  Otherwise the record is the conjuncts of
   [common_conjuncts] of the survivors that are not stated, [c1 & ... &
   cn], where there is one, with the reason there is no full record:
   "survivors" or "no simplification".  Otherwise the layer has none: "says
   nothing", where the full record states nothing, every conjunct of a
   survivor being stated, so that no common conjunct is left either, or
   "<reason>; no common conjunct".  Never both records.

   The first layer.  Its full record is the fact where it is within the
   size and the clause allowances of [limits]; otherwise its common
   conjuncts are the fact, as [Common_fact (why, c)], [why] "size" or
   "clauses" or the reason of the record, where they are within the
   allowances; otherwise there is [No_fact why]: the reason of the record,
   "<reason>; common size" or "<reason>; common clauses".  Where
   [ll_clauses] is [None] no record is within the clause allowance, there
   being none, and the reason is "estimate" in place of "clauses".  With
   [ll_layers] under one there is [No_fact "layers"].

   The chain.  Below a full record of one survivor, its recursive entries
   ([alt_recursive], at the solution) are visited, in telescope order,
   that are known, at the same parameters, of a family for which [finite]
   holds, and descend from the targets of the layer ([descends], a
   constructor [d] finite where [finite (ctor_inductive d)] holds), as
   [emission] asks of a rule, with two differences.  A stuck constant
   [PStuck (Const c)], a hypothesis of the targets as [pat_of] reads it,
   counts as a variable, one node with its occurrences.  And the targets and
   the indices of the entry, as written after the solution, are compared at
   their unfolding by the replacements of [local_eqs] ([unfolded_pattern]),
   so that a layer matched through a replacement descends from what the
   replacement exposes.  With its constants counted as variables, a descent
   holds at every substitution, the unfolding included, so the unfolded
   size of the targets strictly decreases along a chain, and the
   replacements lead back to no term they replace; no substitution
   instantiates the tuples of a chain, whose constants are atoms of the
   fact, and a chain ends within [ll_layers].  An equality that only this
   measure reads justifies no conjunct and is not among the equalities of
   the fact; the trials of the layers record what the fact rests on.  The
   targets are unfolded after the work of their layer is charged, and the
   indices of an entry only where their unfolded size is below twice that
   of the targets, as it is wherever they descend.  The entries are visited
   breadth-first, in the order they are found, and [offer node re] gives
   the layer of the entry [re] of the layer of the node [node]: its targets
   are the index patterns of [re], at which the fields of the layer above
   are rigid.  The stated formulas of a layer below the first are its own
   and the conjuncts, its equations included, of the one alternative of
   each layer above it on its path: the layer stands inside their witnesses
   after their conjuncts, so each holds where it stands; they are compared
   as written, witnesses included.  A layer with no record, a layer all of
   whose conjuncts are stated among them, which says nothing, and an entry
   with no layer, attach nothing and are not descended into.  A layer with
   a record is attached below the layer above, as one more conjunct of its
   one alternative, after its own conjuncts, its equations included, and
   inside its witnesses, which the layer's targets may mention; the layers
   attached below one survivor are in the order attached.  Below a layer
   whose record is a full record of one survivor the walk goes on; a layer
   of two survivors or of common conjuncts ends it there.

   The bounds.  The fact holds at most [ll_layers] layers, the first
   included: where it holds as many and an entry is left, the walk stops,
   and so it does where [offer] refuses the work of a layer, and where the
   whole fact with a layer is over the size or the clause allowance of
   [limits]; that layer is not attached, and the fact is the one with the
   layers attached before it, which was within the allowances.  So a fact
   is never partial: a layer is in it whole, and so is its record.

   Nothing survives.  A layer of a chain whose full record has no survivor
   is below one survivor of each layer above, so the whole fact is
   [$False], with the layers from the first to it, where [$False] is
   within the allowances.

   A record is measured from its conjuncts, size and clause estimate,
   before its formula is built, so a fact over a limit is never built; the
   measures are those of the formula ([size], [clause_estimate]).  The
   equalities of the fact are those that the trials of its layers
   consulted, and of no other layer. *)
val local_fact :
  local_limits -> finite:(string -> bool) ->
  ctor_inductive:(string -> string) -> local_eqs:local_equalities ->
  ('n -> recursive_entry -> 'n offer) -> 'n layer -> 'n local_chain

(* The cover of a family: the patterns at which the generic inverse is
   specialized, the leaves of a tree of index tuples grown from the tuple of
   the informative index formals, the root, by splitting a variable of a
   tuple into one child per constructor of its type.  The walk below is
   independent of the translation, which it reaches through an oracle: what
   a node is, its targets, how much work its visit is, its visit, and the
   children of a split at a variable, each with how much work building it
   is. *)

(* Why a node is a leaf: no survivor demands a split of a variable that may
   be split, and none demands one at the depth limit ([No_demand]); a
   variable that a survivor demands is at the depth limit, and none below
   it may be split ([Depth]: whether that variable may be split is not
   asked); the candidates of the children do not fit the size allowance
   ([Size], whether or not they fit the clause allowance), or they fit it
   and not the clause allowance, or the estimate of a candidate or of
   the generic inverse is unknown ([Clauses]); the work of the walk ran out
   at the node or before it ([Work]). *)
type stop = No_demand | Depth | Size | Clauses | Work

(* "no demand", "depth", "size", "clauses" and "work". *)
val string_of_stop : stop -> string

(* The bounds of a walk: a variable is split only when fewer than
   [lm_depth] constructor layers stand above it along its index path, the
   variables of the root at layer zero and the fields of a split one layer
   below the variable split; the charge of the family is within [lm_size]
   in size and [lm_clauses] in clauses, [None] where the clause allowance
   is unknown, which admits no split; and the work of the walk is within
   [lm_work]. *)
type limits = {
  lm_depth : int;
  lm_size : int;
  lm_clauses : int option;
  lm_work : int;
}

(* The visit of a node: the variables that a surviving branch demands a
   split of, its residual [k = d(...)] holding the bare variable [k] of the
   targets against a constructor; the size and the clause estimate of the
   node's candidate rule ([size], [clause_estimate]); and the candidate,
   the oracle's own. *)
type 'c visit = {
  vs_demands : string list;
  vs_size : int;
  vs_clauses : int option;
  vs_candidate : 'c;
}

(* A child of a split as the oracle offers it: the work of building it,
   counted without building anything, and the builder, which gives the
   child, or [None] where its constructor term is not represented by a
   constructor pattern, which forbids the split. *)
type 'n child = {
  ch_work : int;
  ch_build : unit -> 'n option;
}

(* The translation's side of a walk over nodes ['n] with candidates ['c].
   [co_targets n] are the target patterns of [n], one per informative index
   position; its variables are those of [pat_variables] below.
   [co_work n] is the work of visiting [n], counted without building
   anything ([visit_work]); [co_visit n] builds its candidate.
   [co_split n k] is [None] where [k] is not at a stable data position of a
   type that can be split, which the declarations decide, with nothing
   classified or translated; otherwise the children of [n] at [k], one per
   constructor of [k]'s type in declaration order, their targets those of
   [n] with [k] replaced by the constructor over fresh variables, each with
   its work and its builder ([child]).  The sequence is lazy: the work of a
   child is counted, and the child built, only when the walk comes to it.
   The work of a child is the term nodes that building it reads: the
   declared type of its constructor, the parameters of [k]'s type and the
   types of the variables of [n] that the split rewrites (the
   translation's [cover_split] says which). *)
type ('n, 'c) cover_oracle = {
  co_targets : 'n -> pat list;
  co_work : 'n -> int;
  co_visit : 'n -> 'c visit;
  co_split : 'n -> string -> 'n child Seq.t option;
}

(* A leaf of a cover: its ordinal, from one in breadth-first order; its
   target patterns; whether it was visited; its visit, with its candidate,
   and [None] for the root, which has no candidate, and for a leaf that the
   work stopped before its visit, which has none either; and why it was not
   split. *)
type 'c leaf = {
  lf_ordinal : int;
  lf_targets : pat list;
  lf_visited : bool;
  lf_visit : 'c visit option;
  lf_stop : stop;
}

(* A cover: its leaves in ordinal order, the limits it was walked under,
   the charge of the family in size and in clauses, and the work spent. *)
type 'c cover = {
  cv_leaves : 'c leaf list;
  cv_limits : limits;
  cv_size : int;
  cv_clauses : int;
  cv_work : int;
}

(* Whether the leaf [lf] is the root of its cover: whether every one of its
   targets is a variable.  The targets of the root are its variables, and
   a split puts a constructor pattern in those of each child.  The root has
   no visit, also where the work stopped before visiting it, and every
   other leaf has one ([walk_cover]). *)
val is_root : 'c leaf -> bool

(* [visit_work tm ~local_eqs ~targets] is the work of matching every branch
   of [tm] at [targets] with the local equalities [local_eqs]
   ([match_indices]) and assembling its alternative, in visited term nodes:
   the nodes of the atom of [tm], and for each branch the nodes of the
   targets at their unfolding by the replacements of [local_eqs]
   ([unfolded_size]), and those of its pieces, the guards, the payloads,
   the index patterns and the spine.  An equality that no target reaches
   adds nothing; reading and preparing the equalities is the caller's
   work.  A pattern counts its nodes as the term it stands for, a variable
   one and a constructor one besides its parameters and fields; the terms
   are counted by [size].  The counts saturate at [clause_estimate_cap].
   It walks the pieces and allocates nothing.  The work of building a
   node, its constructor terms and the guards of its variables, is not part
   of it: that is the work of the child ([child]), charged before it is
   built. *)
val visit_work :
  template -> local_eqs:local_equalities -> targets:pat list -> int

(* The variables of [targets] that are patterns themselves, not inside a
   translated term, in the order of a left-to-right, pre-order walk, each
   once: the variables of a node, in the order in which a split is chosen
   among them. *)
val pat_variables : pat list -> string list

(* [instance_targets general specific] is whether the tuple [specific] is
   an instance of the tuple [general]: whether a substitution of patterns
   for the variables of [general] ([pat_variables]) makes it [specific],
   the translated terms of the two compared after it.  The variables of
   the two tuples are renamed apart first, so that two tuples of different
   covers that share a name compare as tuples of their own.  Only those
   pattern variables are renamed: the parameters of the family inside the
   patterns, in the parameters of a constructor pattern and in translated
   terms, are compared by their names.  That is sound for the tuples of
   two covers of one declaration, each built from a fresh translation
   state, in which the parameters get the same names. *)
val instance_targets : pat list -> pat list -> bool

(* [walk_cover limits ~charged oracle root] is the cover grown from the node
   [root], walked breadth-first.  Each node is visited once, after its work
   is charged: the root first, and the children of a split each in turn.  A
   node taken from the queue is split at the leftmost of its variables
   ([pat_variables]) that a survivor of its visit demands, that is above
   the depth limit and that [co_split] splits, every child of it
   represented.  Only the variables above the depth limit are offered to
   [co_split], and none where there is no clause allowance.  The children
   are taken in turn: each is built once its work ([child]) is charged,
   and visited once the work of its visit is.  A child that is not
   represented ends the split, and the next variable is tried; a child
   with an unknown clause estimate ends it too, and the node is a leaf
   with the reason [Clauses].  The split is atomic: it is admitted where
   its children are all visited and the charge of the family, that of the
   node split taken out and those of the children put in, is within both
   allowances; a count is within an allowance when it is at most the
   allowance and below the cap of [clause_estimate], since a count at the
   cap stands for any count from it up.  A split over both allowances
   leaves its node a leaf with the reason [Size].  An admitted split puts the
   children at the end of the queue; otherwise the node is a leaf, and so
   is a node with nothing to split ([stop]), and the children built are
   dropped.  The charge of a node is the size and the clause estimate of
   its candidate where [charged targets candidate] holds of its targets and
   its candidate, and nothing otherwise; the root has no candidate and no
   charge.

   Where the work of a child or of a visit does not fit in what is left of
   [lm_work], or no work is left when a variable is to be offered to
   [co_split], the walk stops: the node being split and every node in the
   queue are leaves, with the reason [Work], in queue order, and the
   children of that split that were built are dropped.  A node in the queue
   was visited when the split that made it was considered, so it keeps that
   visit, and its reason is [Work] whether or not a survivor of it demands
   a split: the walk did not come to it.  The one node that the work can
   stop before its visit is the root, which is then the only leaf, not
   visited and with no candidate.  So every leaf but the root has the visit
   that its parent's split made, and no leaf is partial.  The ordinals are
   given as the nodes become leaves, in breadth-first order.  Without
   [lm_clauses] no split is made, and a node with a demanded variable
   above the depth limit is a leaf with the reason [Clauses]. *)
val walk_cover :
  limits -> charged:(pat list -> 'c -> bool) -> ('n, 'c) cover_oracle ->
  'n -> 'c cover

(* The fields that the matches of the survivors of a candidate solve at
   its targets, summed over the survivors: [sf_solved], every solved field,
   whatever its solution; [sf_weaker], the fields of [weaker_guards] at the
   solved fields whose solution is not a bare variable, the guards that the
   rule states at a type that might compute at a constructor or another
   term put for a field.  A field solved by a variable has its type at that
   variable, at which it computes no further than at the field itself. *)
type solved_fields = {
  sf_solved : int;
  sf_weaker : int;
}

(* The candidate rule of a leaf, as the translation keeps it: the leaf's
   variables, with what the rule's antecedent states of them; the
   constructors that survive at its targets, in constructor order; the
   number of constructors eliminated, and of fields solved beyond those
   that the simplified generic inverse solves; the fields that its
   survivors solve ([solved_fields]); whether a survivor's match
   decomposed a constructor by dependent injectivity ([used]), which the
   rule then rests on; the occurrences of the mutual block in the
   alternatives of the survivors, in order ([alt_recursive]); whether the
   rule states nothing ([pattern_consequent] is [Nothing]); whether the
   translation of the leaf's node, or of a node above it, added an axiom
   that the translation of the family's template does not deliver, which
   the caller drops, so that the rule may mention what is not delivered
   (the translation's [declaration_cover] says why the axioms decide it);
   and the rule, a closed formula. *)
type candidate = {
  cd_variables : formal list;
  cd_survivors : string list;
  cd_eliminated : int;
  cd_solved : int;
  cd_fields : solved_fields;
  cd_dependent : bool;
  cd_recursive : recursive_entry list;
  cd_states_nothing : bool;
  cd_side : bool;
  cd_rule : coqterm;
}

(* [descends ~finite_ctor antecedent consequent] is whether the index tuple
   [consequent] is smaller than the tuple [antecedent] at every instance:
   for every substitution of terms for the variables of the two tuples, and
   every term in the place of each part of [antecedent] that is weighed as
   opaque below, the instance of [consequent] has fewer nodes than that of
   [antecedent], each tuple counted as the sum of the [Coqterms.term_size]
   of the terms of its patterns ([term_of_pat]).

   The measure is the size of each tuple, its variables counted one, and
   the occurrences of each variable, in patterns and in translated terms
   alike.  A substitution adds to a tuple, per occurrence of a variable,
   the size of its term less one, so a consequent smaller than the
   antecedent, in which no variable occurs more often than there, stays
   smaller at every instance.  A stuck term, a constructor of a type for
   which [finite_ctor] does not hold, and a translated term other than a
   variable, a constant or an application of such terms, are opaque: the
   equations of a function can rewrite a stuck term, and an equation such
   as [s = cons a s] is consistent for a coinductive type, so that fewer
   nodes give no descent along a chain of rules.  In the antecedent an
   opaque part counts one, the least a term counts, with no occurrence of
   a variable; a consequent with an opaque part does not descend.  So a
   variable of the consequent that occurs nowhere in the antecedent, as a
   witness does, makes it fail, and so does a variable that occurs there
   only inside an opaque part.  The tuples may be of different lengths, as
   those of two families of a mutual block are: one measure orders the
   tuples of every family of the block. *)
val descends :
  finite_ctor:(string -> bool) -> pat list -> pat list -> bool

(* [emission ~finite ~ctor_inductive ~targets c] is whether the rule of the
   candidate [c] at the targets [targets] is emitted, [Ok ()], or why not,
   the first condition that fails, in this order:
   - "side axiom": the translation of the leaf's node, or of a node above
     it, added something, which is dropped ([cd_side]), so that the rule
     cannot be stated without it;
   - "no simplification": no constructor is eliminated and no field solved
     beyond the generic inverse;
   - "says nothing": the rule states nothing ([cd_states_nothing]);
   - "recursion": an occurrence of the block ([cd_recursive]) is not known,
     not at the same parameters, of a family for which [finite] does not
     hold, or does not descend from the targets ([descends], a constructor
     [d] finite where [finite (ctor_inductive d)] holds).
   A rule may rest on dependent injectivity ([cd_dependent]), which the
   injectivity axioms of the constructors state too.

   The conditions read the same for a data family, whose alternatives each
   end with the equation of the subject with the constructor's spine
   ([alternative]).  A leaf with one survivor, no field solved and nothing
   eliminated is "no simplification": its rule is the generic inverse at
   the leaf's patterns.  No premise states the equation of the subject, so
   a rule of a data family that has a survivor always states something,
   and one with no survivor is the negated typing atom of the subject,
   [~$HasType(w, fin(O))].  An occurrence of the block is the typing atom
   of a field, [$HasType(u, vec(A, k))], whose entry has the field as its
   subject and descends from the targets as the atom of a [Prop]-sorted
   family does; a field whose type holds the family, as [list (tree A n)]
   does, is an occurrence that nothing is known of ([recursive_entry]). *)
val emission :
  finite:(string -> bool) -> ctor_inductive:(string -> string) ->
  targets:pat list -> candidate -> (unit, string) result

(* [refresh_cover cv] is [cv] with fresh names for every variable name in
   it, bound or free: a name [var_<stem>_<n>] gets [refresh_varname
   <stem>], and any other name [x] gets [refresh_varname x], the same at
   each of its occurrences in the cover, in the targets, the demands, the
   variables with their guards and the rules alike.  The renaming is
   injective, so the cover is the same up to the names, and a variable of
   a leaf keeps its name as a binder of the leaf's rule, and in the index
   patterns and the fields of its recursive entries. *)
val refresh_cover : candidate cover -> candidate cover
