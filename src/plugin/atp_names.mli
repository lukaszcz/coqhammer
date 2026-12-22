(* The names of the axioms and symbols which the translation generates, and the
   classification of the premise names an ATP reports back.  A generated name is
   a prefix for its kind, "$_<kind>_", followed by what it is about, a fresh
   number, or both.  Recovering the Coq constant behind a premise is a matter
   of stripping the prefix and the suffix that a split axiom carries.  This
   module needs nothing from Rocq, so that it can be exercised by a plain OCaml
   unit test (tests/unit). *)

(* [name$suffix]: an axiom derived from the axiom [name], or one of several
   that state it. *)
val suffixed : string -> string -> string

(* Axioms.  The argument is the constant, constructor or inductive type the
   axiom is about, or a fresh number [id] where the axiom has no subject. *)
val def_name : string -> string
val typeof_name : string -> string
val tydef_name : string -> string
val inversion_name : string -> string
val inj_name : string -> string
val discrim_name : string -> string -> string (* the two constructors *)
val ctor_code_name : string -> string -> string (* the type, a constructor *)
val link_name : string -> string
val arrow_name : string -> string

(* Symbols.  A lift symbol carries a fresh number [id]. *)
val ctor_bit_name : string -> string -> string (* the type, the bit's position *)
val case_name : string -> string -> string (* the type matched on, [id] *)
val lam_name : string -> string
val fix_name : string -> string -> string (* [id] of the block, the function *)
val type_name : string -> string (* [id], or [<constant>_id] *)
val member_name : string -> string
val prop_name : string -> string
val cast_name : string -> string
val let_name : string -> string -> string (* the variable, [id] *)

(* Whether [s] has the form of a generated name, which no Coq name has. *)
val is_generated_name : string -> bool

val is_ctor_bit_name : string -> bool

(* The constant of a [def_name]; any other name is returned as it is. *)
val drop_def_prefix : string -> string

(* The lift symbol, a [lam_name] or a [type_name], that the axiom named
   [axname] helps to define.  Axioms derived from a lift's definition append a
   suffix ([suffixed]), so the symbol is the axiom name truncated at the first
   [$] after the prefix.  Only the kinds that emit link equations are
   recognized: they are the ones whose symbols a later occurrence can be offered
   for reuse, which is what ownership decides.  Of those, the translation today
   queries the owners of lambda lifts only. *)
val defined_lift_symbol : string -> string option

(* The premise names an ATP reports back.  The get_ functions but [get_hinvs]
   leave out the reserved names, which the translation invents: empty,
   '$'-initial, HAMMER_GOAL, or with the prefix _HAMMER_.  No other filter
   applies, so a Unicode-initial name is kept. *)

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

(* Whether [s] is the name of a local fact. *)
val is_hinv_name : string -> bool

(* The inversion hints: the families of the $_inversion_ axioms and of the
   local facts. *)
val get_inversions : string list -> string list

(* [inversion_hints ~block hinvs hints] is [hints] with each family of a
   local fact of [hinvs] followed by the families of its mutual block
   ([block ind]), since the layers of a local fact may be matched at any
   family of that block.  Each family is kept once, at its first place. *)
val inversion_hints :
  block:(string -> string list) -> hinv list -> string list -> string list

(* The families of the $_inversion_ axioms only: the declarations a minimized
   problem must keep (a local fact travels with its hypothesis). *)
val get_inversion_premises : string list -> string list

(* The names that may own an axiom of the core: bare premise names, the
   subjects of $_typeof_ and $_def_ axioms, and the hypotheses and equalities
   of local facts.  Which of them are local hypotheses is for the caller to
   decide. *)
val get_owners : string list -> string list

(* The (co)inductive types: those of the $_ctor_code_ axioms, and the heads
   [head s] of the types of the subjects [s] of the $_inversion_, $_inj_,
   $_discrim_ (its first type) and $_case_ axioms. *)
val get_types : head:(string -> string option) -> string list -> string list
