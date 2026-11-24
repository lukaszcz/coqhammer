(* The census of a hooked goal: syntactic counts of what pattern rules and
   local facts could act on, read from the goal as the translator reads it.
   The definitions of the fields are in goal_census.ml. *)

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

(* [census goal hyps] counts the goal whose statement is the type of the
   [Defhash] entry [goal], in the context of the [Defhash] entries [hyps],
   its hypotheses.  [Defhash] holds the goal, its hypotheses and the
   accessible definitions, as [Coq_transl.reinit] leaves it.  It raises no
   exception other than [Sys.Break]: an item it cannot count adds to
   [errors] instead. *)
val census : string -> string list -> counts

(* The counts of a goal whose census could not be computed at all: nothing
   counted, one error. *)
val failed : counts

(* The header line of a file of rows: the names of the fields, separated by
   TABs, with no line end. *)
val header : string

(* [row name counts] is the row of the goal [name], in the order of
   [header], with no line end. *)
val row : string -> counts -> string
