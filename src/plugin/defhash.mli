(* Definitions hash *)

open Coqterms

val add_lazy : source:Hh_term.hhdef -> string -> coqdef Lazy.t -> unit
(** [add_lazy ~source name def] adds the kernel declaration [name],
    converted on the first lookup from [source]. *)

val add : coqdef -> unit
(** [add def] adds a declaration that is not the kernel's: it has no
    source. *)

val remove : string -> unit
val clear : unit -> unit
val find : string -> coqdef
(** The declaration [name], converted on the first lookup. *)

val mem : string -> bool

val source : string -> Hh_term.hhdef option
(** The kernel declaration the entry [name] is converted from; [None] when
    there is no entry or [add] made it.  Reading it converts nothing. *)

