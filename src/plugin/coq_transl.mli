(* Translation from Coq to FOL *)

open Hh_term
open Coqterms

(* The name of the declaration of the goal, the conjecture of a problem.  Its
   statement keeps the expanded guards of its binders, which the negated
   conjecture asserts, whatever the product of their alternatives. *)
val conjecture_name : string
val reinit : hhdef list -> unit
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
val speculation_stats : unit -> int * int
(* The siblings that [Coq_erasure.read_constructor] binds the other
   components of a fixpoint block to: those the translation names the
   components by with Hammer MutualFixpoints set, none with it unset. *)
val index_siblings : Coq_erasure.fixpoint_siblings

(* A translation: its value, with the function that prepends the axioms it
   adds to a list of axioms. *)
type 'a axioms_monad = 'a * (fol_axioms -> fol_axioms)

(* [pat_of ctx ~vars t] is the pattern of the term [t] of [ctx], with the
   variables [vars] as pattern variables, and the axioms of its translation.
   [t] is translated once, as a term ([convert_term]: what an equation of the
   inverse translates it by), and the pattern is read off the typed term and
   its translation together.  A variable of [vars] is a [PVar].  A saturated
   application of a constructor is a [PCtor] when
   [Coq_erasure.constructor_argument_mask] answers for it and its translation
   is the constructor applied to the translations of the arguments that are
   not proofs after erasure, as [convert_unbridged] translates an
   application; its parameters are their translations, its proof fields are
   skipped and its informative fields are read in turn.  An application with
   a proof argument that its translation keeps, a constant or a lemma
   application, which the translation does not convert to [$Proof], is not
   such a translation.  Anything else is a [PStuck] of its translation.
   [Spec_rules.term_of_pat] of the pattern is the translation of [t]; a
   pattern that is not raises [Hammer_errors.HammerError]. *)
val pat_of :
  coqcontext -> vars:string list -> coqterm -> Spec_rules.pat axioms_monad

(* [inverse_template ctx indname params] is the template of the inverse of
   the family [indname] at the parameters [params] of [ctx], with no
   [tm_params], and the axioms of its translation.  It is [None] where no
   inverse is emitted: when a constructor of [indname] is missing from the
   declarations, or when [indname] is a data family that is a subset at the
   declaration ([Coq_erasure.classify_decl]).  Any other family has one, an
   enumeration or a family with no constructor included; the latter has no
   branch.  [eq] has one too, though it has no inverse.  Two shapes get a
   template where the inverse states less: a [Prop]-sorted family with no
   parameter and no index that has a constructor, whose inverse is [$True]
   and reads no constructor ([mk_prop_inversion]), while the template reads
   and translates every constructor; and a family with no constructor, whose
   inverse is not emitted and translates nothing ([add_inversion_axioms0]
   stops at [$False]), while the template translates the outer part.  For
   these two shapes the template translates, and so may draw identifiers and
   mint lifts, where the inverse does not, so a caller that assembles the
   generic inverse decides these two shapes before it asks for the
   template.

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
   earlier informative fields as [vars] ([Spec_rules.branch]).

   Wherever [Coq_typing.check_prop] draws no identifier, the fresh
   identifiers are drawn in the order in which the inverse draws them: the
   arity telescope and the subject's name, then the reading of every
   constructor, then the proof casts, then the translations: the premises
   and guards of the outer part in the order of the variables, the
   subject's last, and the branches in constructor order, in each the fields
   in order, then the index patterns from the last position to the first,
   then the spine.  [Coq_typing.check_prop] draws identifiers on a type with
   a [let] whose body binds a variable, since it substitutes the [let] with
   [dsubst], which renames every binder it meets, and where evaluating the
   type reads back a substitution into a term that binds a variable.  The
   inverse asks it of its variables more often than the
   template: of each variable of the outer part twice ([mk_guards], then
   [make_fol_forall]) where the template asks once; of the index formals
   once per constructor ([mk_inversion_conjs]); and of a formal in each
   index equation and of the subject in the constructor equation, which it
   converts ([convert_term], through
   [Coq_erasure.proof_like_after_erasure]), where the template converts
   neither.  On such a type the two differ by a renaming of fresh
   identifiers only. *)
val inverse_template :
  coqcontext -> string -> coqterm list ->
  Spec_rules.template option axioms_monad

(* [declaration_template indname] is the template of the inverse of
   [indname] at its own parameters, which are the formals of [tm_params],
   with their guards, as [inverse_template] builds it in the empty context,
   drawing its identifiers as that function does: in the order of the
   inverse wherever [Coq_typing.check_prop] draws none.  It is built once for
   the population of the declarations and kept with the caches of the
   declarations.  The first use is the template as built; a
   later one is the template under [Spec_rules.refresh_template], so that no
   two formulas share a binder name.  Every use adds the axioms of the
   translation and delivers its structural dependencies and the ownership of
   its lifts to what is being translated, as a cached lift does. *)
val declaration_template : string -> Spec_rules.template option axioms_monad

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
