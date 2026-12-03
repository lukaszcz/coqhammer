open Hh_term

(* What the ATP used in the proof, read off the decoded names of the axioms
   of its core (see Atp_names).  The name lists overlap, each cut from the
   names by its own rule.  A bare name has no axiom-kind prefix ($_def_,
   $_typeof_, ...); the subject of a prefixed name is what follows the
   prefix, without the suffix ($...) of a split axiom.  The comment of a
   field names the filter that applies:
   - good: Atp_names.is_good_dep, a nonempty name that begins with an ASCII
     letter or '_' but not with _HAMMER_; a Unicode-initial name fails it;
   - unreserved: not empty, not '$'-initial, not HAMMER_GOAL and not
     beginning with _HAMMER_; no initial-letter filter.
   A good name is unreserved unless it is HAMMER_GOAL, so, for every name
   but HAMMER_GOAL, deps <= typed_names <= owners, typings <= typed_names
   and defs <= owners (<= for inclusion).  Always inversion_premises <=
   inversions.  The families of [hinvs] are in [inversions], and their
   hypotheses and equalities in [owners], when unreserved.  Every list but
   [deps], [injections] and [discrims] is sorted, without duplicates.
   Who reads which:
   - Hammer_main.get_tac_args: [deps], its hypotheses as locals and the rest
     resolved as globals; [defs] that are not hypotheses; [owners] that are
     hypotheses, kept by clearing under OwnerRetention; [inversions] and
     [cases], the inversion hints, each of which must resolve to an
     inductive type, and [hinvs], each family of which it follows with the
     other families of its mutual block (Hammer_main.block_hints);
   - Hammer_main.directed_hyps: [inversion_premises], [hinvs] and
     [typed_names];
   - [get_atp_deps], selecting a minimized problem: [deps], [defs],
     [typings], [types] and [inversion_premises]; [minimize] and
     Hammer_main.report_success compare the lengths of [deps] (and [defs]);
   - [prn_atp_info]: [deps], [defs], [inversions] and [cases], with Debug
     also [status], [owners], [inversion_premises] and [hinvs];
     Hammer_main.report_success prints it with [inversions] as
     Hammer_main.block_hints extends them;
   - none: [injections] and [discrims]. *)
type atp_info = {
  status : Atp_names.szs_status; (* the accepted status of the output the rest is read from *)
  deps : string list; (* bare names, hypotheses included; good *)
  defs : string list; (* subjects of $_def_; good *)
  typings : string list; (* subjects of $_typeof_; good *)
  cases : string list; (* suffixed subjects of $_case_, every such prefix peeled; good *)
  inversions : string list; (* [inversion_premises] and the families of [hinvs]; unreserved *)
  injections : string list; (* subjects of $_inj_, suffix kept; good *)
  discrims : (string * string) list; (* the two types of $_discrim_<a>$<b>; good *)
  (* (co)inductive types: of the $_ctor_code_ axioms, unfiltered, and the
     good heads of the target types (in Defhash) of the subjects of
     $_inversion_, $_inj_, $_discrim_ and $_case_ *)
  types : string list;
  (* [typed_names], subjects of $_def_, and the hypotheses and equalities of
     [hinvs]; unreserved *)
  owners : string list;
  typed_names : string list; (* bare names and subjects of $_typeof_; unreserved *)
  inversion_premises : string list; (* subjects of $_inversion_; unreserved *)
  hinvs : Atp_names.hinv list; (* the $_hinv_ names with no empty segment; unfiltered *)
}

val prn_atp_info : atp_info -> string

(* The accessible objects a minimized problem keeps for the ATP output
   [info]: those it names as dependencies, definitions, typings, types or
   families of its [$_inversion_] axioms.  [minimize] selects with it. *)
val get_atp_deps : hhdef list (* all deps *) -> atp_info -> hhdef list

(* The first status of the ATP output file that [Atp_names.szs_success_of_line]
   accepts, if any.  A missing or unreadable file reports none.  This is the
   one gate between a prover's output and reconstruction, shared by the live
   path, the evaluation hook and hammer_replay. *)
val read_status : string (* file name *) -> Atp_names.szs_status option

(* What the proof in the output file used, recorded with the status the gate
   accepted for that file. *)
val extract_eprover_data : Atp_names.szs_status -> string (* file name *) -> atp_info
val extract_vampire_data : Atp_names.szs_status -> string (* file name *) -> atp_info
val extract_z3_data : Atp_names.szs_status -> string (* file name *) -> atp_info
val extract_cvc4_data : Atp_names.szs_status -> string (* file name *) -> atp_info

(* Publishes through Paired_output the problem [write_atp_file] writes, at
   the path [problem], with its provenance sidecar at [provenance] and the
   [companions] (path, writer); the problem is the commit file, and its bytes
   are those [write_atp_file] writes.  The sidecar has the line
   "# sha256 <the SHA-256 of the problem's bytes, in lowercase hex>", then
   one line "<name>\t<origin>[,<origin>...]" per formula of the problem, the
   conjecture included, where <name> is spelt as Tptp_out.formula_name spells
   it and an origin names a bundle that holds the formula
   (Coq_transl.problem_provenance):
   - goal: the conjecture's;
   - hyp:<id>: that of the hypothesis or local definition <id>;
   - global:<name>: that of a declaration of the environment;
   - background: none, for the fixed background axioms of every translation
     and the definitional axioms the TPTP writer adds itself
     (Tptp_out.write_fol_problem: $adef_, $tdef_), those about a symbol of a
     hypothesis or of the goal included.  Such an axiom defines an arity
     variant or the type predicate of one symbol in terms of that symbol, and
     no global or background axiom mentions a symbol of a hypothesis or of
     the goal or what the writer defines from it, so the axiom extends the
     global and background axioms conservatively: a contradiction among it
     and them is a contradiction of them alone.  A slice of the global and
     background formulas may therefore mention a local symbol through such a
     definition.
   Each line's origins are sorted, without duplicates, and the lines are
   sorted, both in byte order. *)
val publish_atp : problem:string -> provenance:string ->
  companions:(string * (out_channel -> unit)) list ->
  hhdef list (* filtered deps *) -> hhdef list (* hyps *) ->
  hhdef list (* all deps *) -> hhdef (* goal *) -> unit
val write_atp_file : string (* file name *) -> hhdef list (* filtered deps *) ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) -> unit

val minimize : atp_info ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) ->
  atp_info

(* Runs the enabled ATPs and returns the name of the one that succeeded
   together with what it used.  Reporting is left to the caller: the greedy
   schedule runs each prover in a forked child, so only the parent knows which
   result was actually taken. *)
val predict : hhdef list (* filtered deps *) -> hhdef list (* hyps *) ->
  hhdef list (* all deps *) -> hhdef (* goal *) ->
  string (* prover that succeeded *) * atp_info

(* Detect ATPs and set the hammer options in opt.ml (?_enabled)
   accordingly. Returns true if at least one prover found, false
   otherwise. *)
val detect : unit -> bool
