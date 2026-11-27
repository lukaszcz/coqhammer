
open Hh_term
open Coqterms

(* convert hhterm to coqterm *)
val to_coqdef : hhdef -> coqdef

(* When the raw value [tm] is [fun xs => fix_k B] or [fun xs => cofix_k B], a
   possibly empty run of lambdas around a [fix] or [cofix], the names of the
   components of the block [B] as they are bound, [k], and the function that
   gives [fun xs => fix_j B] for any [j]: [tm] with [j] in place of [k] and
   nothing else changed.  [None] when [tm] is not of this form. *)
val fixpoint_block : hhterm -> (string list * int * (int -> hhterm)) option
