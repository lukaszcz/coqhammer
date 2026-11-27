(* Definitions hash *)

open Coqterms

val add_lazy : string -> coqdef Lazy.t -> unit
val add : coqdef -> unit
val remove : string -> unit
val clear : unit -> unit
val find : string -> coqdef
(** The declaration [name], converted on the first lookup.  The fresh
    identifiers the conversion consumes are kept
    ([Coqterms.keeping_unique_ids]), wherever the lookup is made. *)

val mem : string -> bool
