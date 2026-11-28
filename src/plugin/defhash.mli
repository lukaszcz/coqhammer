(* Definitions hash *)

open Coqterms

val add_lazy :
  facts:Hh_term.kernel_facts Lazy.t -> string -> coqdef Lazy.t -> unit
(** [add_lazy ~facts name def] adds the declaration [name], converted on the
    first lookup, with the facts the kernel records of it. *)

val add : coqdef -> unit
(** [add def] adds a declaration that is none of the kernel's, with
    [Hh_term.No_facts]. *)

val remove : string -> unit
val clear : unit -> unit
val find : string -> coqdef
(** The declaration [name], converted on the first lookup.  The fresh
    identifiers the conversion consumes are kept
    ([Coqterms.keeping_unique_ids]), wherever the lookup is made. *)

val mem : string -> bool

val kernel_facts : string -> Hh_term.kernel_facts option
(** The facts the kernel records of the declaration [name], [None] when
    [name] has no entry.  They are added and removed with the entry. *)
