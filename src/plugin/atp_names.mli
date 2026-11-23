(* Classification of the premise names an ATP reports back.  The names are the
   ones tptp_out emitted, so recovering the Coq constant behind one is a matter
   of stripping the axiom-kind prefix and the suffix that a split axiom carries.
   This module holds the part of that decoding which needs nothing from Rocq, so
   that it can be exercised by a plain OCaml unit test (tests/unit). *)

val is_good_dep : string -> bool

val remove_duplicates : string list -> string list

(* Drop the suffix a split axiom carries: $_def_c$conj -> c *)
val strip_dollar_suffix : string -> string

(* The type a case axiom is about, with any number of $_case_ prefixes peeled
   off, or "$none" when the name carries no subject. *)
val case_name_subject : string -> string

val get_deps : string list -> string list
val get_defs : string list -> string list
val get_typings : string list -> string list
val get_cases : string list -> string list

(* A local fact $_hinv_<h>$<ind>$<e1>...$<en>: the hypothesis [h] it inverts,
   the family [ind] of [h]'s type, and the local equalities [e1 ... en] that
   matching used.  A name with an empty segment is dropped. *)
type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }
val get_hinvs : string list -> hinv list

(* The inversion hints: the families of the $_inversion_ axioms, generic
   inverse or pattern rule ($_inversion_<ind>$<n>), and of the local facts.
   Both sources obey one rule: reserved and internal names are excluded, and
   no initial-letter filter applies, so a Unicode-initial family is kept. *)
val get_inversions : string list -> string list

(* The families of the $_inversion_ axioms only: the declarations a minimized
   problem must keep.  A local fact travels with its hypothesis, so its family
   is not one of them.  Filtered as for [get_inversions]. *)
val get_inversion_premises : string list -> string list

(* The names that may own an axiom of the core: bare premise names, the
   subjects of $_typeof_ and $_def_ axioms, and the hypotheses and equalities
   of local facts, with reserved and internal names excluded.  No initial-letter
   filter applies, so a Unicode-initial local survives; a qualified global is
   kept whole.  Which candidates are local hypotheses is for the caller. *)
val get_owners : string list -> string list
val get_injections : string list -> string list
val get_constructor_code_types : string list -> string list
val get_discrims : string list -> (string * string) list
