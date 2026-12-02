
open Hh_term
open Coqterms

(* convert hhterm to coqterm *)
val to_coqdef : hhdef -> coqdef

(* The carrier [A] of a raw type [@eq A x y], an application of Leibniz
   equality to its three arguments, converted as [to_coqdef] converts a
   term: the type that the translation drops where it reads the
   application as the equation of [x] and [y].  The application is
   recognized by the test by which the conversion lowers [eq] to that
   equation, so [None] wherever it does not, as with [opt_translate_eq]
   unset (a compile-time constant, set), and for any other raw type. *)
val equality_carrier : hhterm -> coqterm option

(* When the raw value [tm] is [fun xs => fix_k B] or [fun xs => cofix_k B], a
   possibly empty run of lambdas around a [fix] or [cofix], the names of the
   components of the block [B] as they are bound, [k], and the function that
   gives [fun xs => fix_j B] for any [j]: [tm] with [j] in place of [k] and
   nothing else changed.  [None] when [tm] is not of this form. *)
val fixpoint_block : hhterm -> (string list * int * (int -> hhterm)) option
