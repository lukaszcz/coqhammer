(* The inversion axioms of an inductive family: the template of its inverse
   and the generic inverse. *)

open Coqterms
open Transl_state

(* The pattern of a term, translated once as an equation of the inverse
   translates it, with the axioms of that translation. *)
val pat_of : coqcontext -> varying:string list -> vars:string list ->
  coqterm -> Spec_rules.pat axioms_monad

(* The pattern of a term read before it is translated: that of [pat_of] with
   the parameters and the stuck terms as the term has them. *)
val source_pat : coqcontext -> varying:string list -> vars:string list ->
  coqterm -> Spec_rules.pat

(* The template of the inverse of an inductive at closed parameters. *)
val inverse_template : string -> coqterm list ->
  Spec_rules.template option axioms_monad

(* Whether the local facts may be derived from the inverse of
   an inductive at the given parameters. *)
val optional_scope : coqcontext -> string -> coqterm list -> bool

(* The alternatives of the generic inverse of a template, one per branch. *)
val inverse_alternatives : Spec_rules.template -> Spec_rules.alternative list

(* The rule of the generic inverse of a template with the given
   alternatives. *)
val inverse_rule : Spec_rules.template -> Spec_rules.alternative list -> coqterm

(* What an informative index position is, by its type at the declaration's
   formal parameters ([index_position]). *)
type index_position = Data_position | Type_index | Not_stable
val index_position : coqterm -> index_position

(* The positions of the informative indices of a family, given its arity
   telescope and the number of its parameters. *)
val informative_positions : (string * coqterm) list -> int ->
  index_position list

(* The generic inverse of an inductive, [Prop]-sorted with [prop], where it
   is switched on. *)
val add_inversion_axiom : string -> prop:bool -> unit axioms_monad
