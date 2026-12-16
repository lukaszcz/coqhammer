(* Classification of the premise names an ATP reports back.  The names are the
   ones tptp_out emitted, so recovering the Coq constant behind one is a matter
   of stripping the axiom-kind prefix and the suffix that a split axiom carries.
   This module holds the part of that decoding which needs nothing from Rocq, so
   that it can be exercised by a plain OCaml unit test (tests/unit). *)

(* Whether a prover output line reports an SZS status after which a
   reconstruction is attempted: Theorem or ContradictoryAxioms (a refutation
   of the axioms; Rocq still checks the reconstructed proof).  The line must
   be, after an optional '#' or '%', the words [SZS status] and the exact
   status token as its first three words. *)
val szs_success_of_line : string -> bool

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
   matching used. *)
type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }
val get_hinvs : string list -> hinv list

(* The name of the local fact [h], which [get_hinvs] reads back. *)
val hinv_name : hinv -> string

(* The inversion hints: the families of the $_inversion_ axioms and of the
   local facts.  Reserved names (empty, '$'-initial, HAMMER_GOAL, or with the
   prefix _HAMMER_) are excluded; no initial-letter filter applies, so a Unicode-initial
   family is kept. *)
val get_inversions : string list -> string list

(* [inversion_hints ~block hinvs hints] is [hints] with each family of a
   local fact of [hinvs] followed by the families of its mutual block
   ([block ind]), since the layers of a local fact may be matched at any
   family of that block.  Each family is kept once, at its first place. *)
val inversion_hints :
  block:(string -> string list) -> hinv list -> string list -> string list

(* The families of the $_inversion_ axioms only: the declarations a minimized
   problem must keep (a local fact travels with its hypothesis).  Filtered as
   for [get_inversions]. *)
val get_inversion_premises : string list -> string list

(* The names that may own an axiom of the core: bare premise names, the
   subjects of $_typeof_ and $_def_ axioms, and the hypotheses and equalities
   of local facts, filtered as for [get_inversions].  Which of them are local
   hypotheses is for the caller to decide. *)
val get_owners : string list -> string list
val get_injections : string list -> string list
val get_constructor_code_types : string list -> string list
val get_discrims : string list -> (string * string) list
