
open Hh_term
open Coqterms

(* convert hhterm to coqterm *)
val to_coqdef : hhdef -> coqdef

(* The carrier [A], converted, of a raw type [@eq A x y] that the conversion
   lowers to the equation [x = y], dropping [A]; [None] for any other raw
   type. *)
val equality_carrier : hhterm -> coqterm option

(* When the raw value [tm] is [fun xs => fix_k B] or [fun xs => cofix_k B]
   (possibly with no lambdas): the names of the components of [B], [k], and
   the function giving [tm] with [j] in place of [k].  [None] otherwise. *)
val fixpoint_block : hhterm -> (string list * int * (int -> hhterm)) option
