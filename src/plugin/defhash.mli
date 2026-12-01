(* Definitions hash *)

open Coqterms

val add_lazy : source:Hh_term.hhdef -> string -> coqdef Lazy.t -> unit
(** [add_lazy ~source name def] adds the declaration [name] of the kernel,
    converted on the first lookup, with [source], the declaration it is
    converted from, which holds the facts the kernel records of it. *)

val add : coqdef -> unit
(** [add def] adds a declaration that is none of the kernel's: it has no
    source, and its facts are [Hh_term.No_facts]. *)

val remove : string -> unit
val clear : unit -> unit
val find : string -> coqdef
(** The declaration [name], converted on the first lookup.  The fresh
    identifiers the conversion consumes are kept
    ([Coqterms.keeping_unique_ids]), wherever the lookup is made. *)

val mem : string -> bool

val source : string -> Hh_term.hhdef option
(** The declaration of the kernel that the entry [name] is converted from,
    [None] when [name] has no entry or one that [add] made.  It is added and
    removed with the entry, and reading it converts nothing. *)

val kernel_facts : string -> Hh_term.kernel_facts option
(** The facts the kernel records of the declaration [name], those of its
    [source], or [Hh_term.No_facts] when it has none; [None] when [name] has
    no entry. *)
