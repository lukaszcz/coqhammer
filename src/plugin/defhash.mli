(* Definitions hash *)

open Coqterms

val add_lazy : source:Hh_term.hhdef -> string -> coqdef Lazy.t -> unit
(** [add_lazy ~source name def] adds the kernel declaration [name],
    converted on the first lookup from [source]. *)

val add : coqdef -> unit
(** [add def] adds a declaration that is not the kernel's: it has no source
    and no facts. *)

val remove : string -> unit
val clear : unit -> unit
val find : string -> coqdef
(** The declaration [name], converted on the first lookup. *)

val mem : string -> bool

val source : string -> Hh_term.hhdef option
(** The kernel declaration the entry [name] is converted from; [None] when
    there is no entry or [add] made it.  Reading it converts nothing. *)

val kernel_facts : string -> Hh_term.kernel_facts option
(** The kernel facts of the [source] of [name], [Hh_term.No_facts] when it
    has no source; [None] when [name] has no entry. *)
