(* Classification of the premise names an ATP reports back.  The names are the
   ones tptp_out emitted, so recovering the Coq constant behind one is a matter
   of stripping the axiom-kind prefix and the suffix that a split axiom carries.
   This module holds the part of that decoding which needs nothing from Rocq, so
   that it can be exercised by a plain OCaml unit test (tests/unit). *)

(* The SZS statuses after which a reconstruction is attempted: a proof of the
   conjecture, or a refutation of the axioms that needs no conjecture.
   Neither closes a goal by itself; Rocq checks the reconstructed proof. *)
type szs_status = Theorem | ContradictoryAxioms

val string_of_szs_status : szs_status -> string

(* The accepted statuses: every constructor of [szs_status], in order. *)
val szs_success_statuses : szs_status list

(* The status a prover output line reports, if it is one of the above: after
   an optional '#' or '%' and blanks, the words [SZS status] and the exact
   status token, then the end of the line or a blank.  A longer token such as
   [TheoremX], another status, or the words anywhere else give [None]. *)
val szs_success_of_line : string -> szs_status option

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

(* The name of the local fact [h]: [$_hinv_<owner>$<ind>], followed by
   [$<e>] for each of the equalities, in the order given.  The one place the
   translation names a local fact; [get_hinvs] reads the name back. *)
val hinv_name : hinv -> string

(* The inversion hints: the families of the $_inversion_ axioms, generic
   inverse or pattern rule ($_inversion_<ind>$<n>), and of the local facts.
   Both sources obey one rule: reserved and internal names are excluded, and
   no initial-letter filter applies, so a Unicode-initial family is kept. *)
val get_inversions : string list -> string list

(* [inversion_hints ~block hinvs hints] are the inversion hints [hints]
   as reconstruction is given them: each family of a local fact of [hinvs]
   among them followed by the families of its mutual block, [block ind]
   being those of the block of [ind] in the order of its declaration.  So
   a local fact hints its family first and then every other family of the
   block, which the layers of its chain may be matched at: they are
   matched at families of that block alone.  Each family is kept once, at
   its first place, and the others keep their order; a family of no local
   fact, as of an $_inversion_ axiom alone, adds no other. *)
val inversion_hints :
  block:(string -> string list) -> hinv list -> string list -> string list

(* The families of the $_inversion_ axioms only: the declarations a minimized
   problem must keep.  A local fact travels with its hypothesis, so its family
   is not one of them.  Filtered as for [get_inversions]. *)
val get_inversion_premises : string list -> string list

(* The names whose type an axiom of the core states: bare premise names, a
   proof premise being its own statement, and the subjects of $_typeof_
   axioms.  Filtered as for [get_owners]. *)
val get_typed_names : string list -> string list

(* The names that may own an axiom of the core: bare premise names, the
   subjects of $_typeof_ and $_def_ axioms, and the hypotheses and equalities
   of local facts, with reserved and internal names excluded.  No initial-letter
   filter applies, so a Unicode-initial local survives; a qualified global is
   kept whole.  Which candidates are local hypotheses is for the caller. *)
val get_owners : string list -> string list
val get_injections : string list -> string list
val get_constructor_code_types : string list -> string list
val get_discrims : string list -> (string * string) list
