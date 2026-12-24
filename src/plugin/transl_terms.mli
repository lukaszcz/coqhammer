(* The translation of terms, propositions, type guards and definitions, with
   the lifting of functions, fixpoints, case expressions and types. *)

open Coqterms
open Transl_state

(* The declaration of the inductive that a type is an application of, and the
   arguments of the type. *)
val inductive_application : coqterm ->
  ((string list * int * coqterm * coqterm) * coqterm list) option

(* The inductive, parameters, indices, class tag and class of a type at which
   a guard has an expansion, [None] where the guard is the typing atom. *)
val expanded_occurrence : coqcontext -> coqterm ->
  (string * coqterm list * coqterm list * Coq_erasure.class_tag
   * Coq_erasure.ind_class Lazy.t) option

(* By symbol, the axioms of the membership definitions. *)
val definition_bundles : (string, fol_axioms) Hashtbl.t

(* The translation of a quantifier over the binder, with the translation of
   its body. *)
val convert_quant : coqcontext -> string -> string * coqterm * coqterm ->
  (coqcontext -> coqterm -> coqterm axioms_monad) -> coqterm axioms_monad

(* The translation of a term, in a position where a term is expected. *)
val convert_term : coqcontext -> coqterm -> coqterm axioms_monad

(* The translation of a proposition as a formula. *)
val prop_to_formula : coqcontext -> coqterm -> coqterm axioms_monad

(* [make_guard ctx ty x]: the formula that states of [x], a translated term,
   the type [ty]; at a product it is a typing atom of the lifted type.
   [type_to_guard] unfolds the product. *)
val make_guard : coqcontext -> coqterm -> coqterm -> coqterm axioms_monad
val type_to_guard : coqcontext -> coqterm -> coqterm -> coqterm axioms_monad

(* The universal closure of a proposition over variables, with no guards.  A
   variable that is a proof is erased from the proposition, and leaves the
   proposition that it proves as a premise only with [keep_premises]. *)
val make_fol_forall :
  ?convert_body:(coqcontext -> coqterm -> coqterm axioms_monad) ->
  ?keep_premises:bool ->
  coqcontext -> (string * coqterm) list -> coqterm -> coqterm axioms_monad

(* The guard of each of the variables bound after the context, and the
   context that binds them all. *)
val binder_guards : coqcontext -> (string * coqterm) list ->
  ((string * coqterm) list * coqcontext) axioms_monad

(* The defining axioms of a constant. *)
val add_def_eq_axiom : coqdef -> unit axioms_monad

(* Clears the membership definitions and the unfoldings seen. *)
val clear_problem : unit -> unit
