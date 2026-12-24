(* Evaluation of closed Rocq terms in a bounded number of steps. *)

open Coqterms

type value =
  | Literal of Constr.t
  | Data of Names.constructor * value Lazy.t list
  (* a constructor applied to its parameters and arguments *)
  | Elements of value Lazy.t Parray.t
  | Function of (value Lazy.t -> value)
  | Family of Names.GlobRef.t * value Lazy.t list
  (* a type or a proposition with a name, which is not unfolded, applied *)
  | Product of value Lazy.t * value Lazy.t
  | Term of coqterm
  (* a type, or a term about which nothing is known *)

(* The evaluation is stuck, on an axiom or on a [Term], or takes too long. *)
exception No_value

(* The name of a constant in the translation. *)
val constant_name : Names.Constant.t -> string

(* Starts a new problem, with the steps for all its evaluations. *)
val reset : unit -> unit

(* Forgets the environment and the values of the last problem. *)
val clear : unit -> unit

(* Runs an evaluation with the steps of one.  The functions below have to be
   called in it, also through the values that they return. *)
val bounded : (unit -> 'a) -> 'a

val constant : Names.Constant.t -> value
val apply : value -> value Lazy.t -> value

(* Whether a proposition has a proof.  This is decided for a defined one by what
   it unfolds to; for an implication by its parts; and for an inductive one by
   its constructors, of which one must have premises that hold and the same
   indices, which must be data.  So equations and connectives need no rules of
   their own.  There is no answer where it depends on a variable, as the premise
   [le n m] of [le_S], or on an axiom. *)
val holds : value -> bool

(* The term for a value.  An array has none. *)
val to_term : value -> coqterm
