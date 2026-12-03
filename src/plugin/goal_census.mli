(* The census of a hooked goal: syntactic counts of what pattern rules and
   local facts could act on, read from the goal as the translator reads it,
   and what the translation gives it with the two switched on.  The
   definitions of the fields are in goal_census.ml. *)

type counts = {
  families : string list;
  ctor_headed_families : string list;
  hyp_pred : int;
  hyp_data : int;
  hyp_pred_at_ctor : int;
  hyp_data_at_ctor : int;
  hyp_single_ctor : int;
  compound_params : int;
  expanded_in_term_position : int;
  poly_pred_tyvar : int;
  prop_as_type_param : int;
  errors : int;
}

(* The second set of fields of a goal: what the pattern rules, the local
   facts and the fixpoint blocks give it. *)
type spec

(* [census defs goal hyps] is the census of the goal whose statement is the
   type of the declaration [goal], in the context of the declarations
   [hyps], its hypotheses, innermost first; [defs] are the goal's, its
   hypotheses' and the accessible declarations.  The translation state is
   begun with [defs] as [Provers.prepare_atp] begins a problem's.  The
   counts are read from [Defhash] as [Coq_transl.reinit] leaves it.  The
   second set is read from the translation of [defs] with Hammer
   PredicatePatternRules, DataPatternRules and LocalFacts set: the covers
   in both charging modes, each from a translation state of its own, and
   the local facts from another.  A mutual fixpoint block is reported
   where the statement or the context mentions one of its components
   directly; a block that only the body of another definition reaches is
   not.  It writes nothing to the decision log
   ([Coq_erasure.without_decision_log]).  Then the switches, the charging
   mode and the counts of [Coq_transl.take_cover_count] and
   [Coq_transl.take_hyp_template_count] are again as they were before it,
   and the translation state is cleared ([Coq_transl.cleanup]), so that no
   later problem depends on it, whether it returns or raises.  It raises
   no exception other than [Sys.Break] and those of [Coq_transl.reinit]:
   an item it cannot count adds to [errors], and one it cannot read to the
   field [spec_errors], instead. *)
val census : Hh_term.hhdef list -> string -> string list -> counts * spec

(* The counts of a goal whose census could not be computed at all: nothing
   counted, one error. *)
val failed : counts

(* The second set of a goal whose census could not be computed at all:
   nothing read, one error. *)
val spec_failed : unit -> spec

(* The header line of a file of rows: the names of the fields, separated by
   TABs, with no line end. *)
val header : string

(* [row name counts spec] is the row of the goal [name], in the order of
   [header], with no line end. *)
val row : string -> counts -> spec -> string
