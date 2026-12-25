(* Finds the values of the variables of an axiom at which the axiom is of use in
   a problem.

   An axiom is of use where its other terms occur in the problem: a prover uses
   [forall x y, ltb x y = true -> R x y] for [R 2 3], at 2 and 3.  So the
   variables get their values from matches of the terms of the axiom with those
   of the problem, as in the E-matching of SMT solvers.  A term may also come
   from another axiom, or be equal to one of the problem.  Therefore one
   variable may take any literal of its type instead: with more of them, the
   number of the instances would not be linear in that of the literals. *)

open Coqterms

(* An application in an axiom. *)
type occurrence = {
  head : coqterm;
  args : coqterm list;
  types : coqcontext;
  (* the variables that are types or propositions *)
  computed : coqterm list;
  (* the arguments with a literal or a value computed from one *)
  size : int Lazy.t;
  (* that of the term *)
}

module Table : Hashtbl.S with type key = coqterm

(* The variables that need values, with their types if these are primitive. *)
type variables = (string * string option) list

type values = (string * coqterm) list

type solution = {
  values : values;
  computed : coqterm list;
  (* those of the values that are a part of a computed argument of a term
     without variables *)
}

type problem

(* A problem in which any of [literals] may be taken for a variable of its type.
   [literal_type] gives the type of a term if that is a literal.  A primitive
   operation, told by [is_operation], matches any term, and another definition
   also any term with a head that [is_value] tells to be that of a value.  The
   terms to match with, [targets], are tried in their order.  No variable is
   bound in two axioms or twice in one. *)
val create :
  targets:occurrence list -> literals:(coqterm * string) list ->
  literal_type:(coqterm -> string option) ->
  is_operation:(string -> bool) -> is_definition:(string -> bool) ->
  is_value:(string -> bool) -> problem

(* The variables with the terms of the axiom that can give each a value. *)
type places

(* The places among the given occurrences.  The variables [types] stand for
   types.  They need no values, but take those that a match gives, since the
   type of another variable may be one of them.  With [needs_literal], the first
   match has to give a literal or a computed value. *)
val places :
  problem -> types:string list -> needs_literal:bool -> variables ->
  occurrence list -> places

(* Adds terms to match with, before the older ones.  The new ones among them are
   the recent terms from then on.  Whether there are any. *)
val add_targets : problem -> occurrence list -> bool

(* The heads of the recent terms.  At first, these are the terms with a computed
   argument and without variables. *)
val recent_heads : problem -> coqterm list

(* The solutions, with [guess] those in which one variable is any literal, and
   [None] for each match that gives none, so that the caller can let several
   searches take turns.  A match takes the size of the term from [steps], and a
   guess takes 1, and nothing is tried once they are used up.  With
   [use_recent], only the solutions of which the first match is with a recent
   term. *)
val solutions :
  problem -> places -> steps:int ref -> guess:bool -> use_recent:bool ->
  solution option Seq.t
