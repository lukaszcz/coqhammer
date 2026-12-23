(* The axioms that a declaration states of its symbol whatever its body is:
   the typing of a constant, and the injectivity and the discrimination of
   constructors. *)

open Coqterms
open Transl_state

(* The typing axiom of a constant at a type. *)
val add_typing_axiom : string -> coqterm -> unit axioms_monad

(* Whether an inductive erases to its carrier at every occurrence, so that it
   has no constructor symbol for the structural axioms to describe. *)
val skip_refinement_decl_axioms : string -> bool

(* [add_injection_axioms params_num constr]: the injectivity of [constr]. *)
val add_injection_axioms : int -> string -> unit axioms_monad

(* The number of binary digits of a natural number. *)
val bit_width : int -> int

(* [add_discrimination name num terms]: the [terms], among [num] with distinct
   ordinals, have disjoint images.  Each is given by its ordinal, its name, its
   arguments and the term itself; the predicates that separate many terms are
   named after [name]. *)
val add_discrimination :
  string -> int -> (int * string * coqcontext * coqterm) list -> unit axioms_monad

(* [add_constructor_discrimination indname num_constructors available]: the
   discrimination of the constructors [available] of [indname], each with its
   ordinal among all [num_constructors]. *)
val add_constructor_discrimination : string -> int -> (int * string) list ->
  unit axioms_monad
