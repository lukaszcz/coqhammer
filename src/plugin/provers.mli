open Hh_term

(* What the ATP used in the proof, read off the decoded names of the axioms
   of its core (see Atp_names).  A bare name has no axiom-kind prefix; the
   subject of a prefixed name is what follows the prefix, without the
   suffix ($...) of a split axiom.  No field but [hinvs] holds a name
   Atp_names reserves.  Every list but [deps] and [inversions] is sorted,
   and none but [deps] has duplicates. *)
type atp_info = {
  deps : string list; (* bare names, hypotheses included *)
  defs : string list; (* subjects of $_def_ *)
  typings : string list; (* subjects of $_typeof_ *)
  cases : string list; (* suffixed subjects of $_case_, every such prefix peeled *)
  (* [inversion_premises] and the mutual blocks of the families of [hinvs]
     (Atp_names.inversion_hints) *)
  inversions : string list;
  (* (co)inductive types: of the $_ctor_code_ axioms, and the heads of the
     target types (in Defhash) of the subjects of $_inversion_, $_inj_,
     $_discrim_ and $_case_ *)
  types : string list;
  (* bare names, subjects of $_typeof_ and of $_def_, and the hypotheses and
     equalities of [hinvs] *)
  owners : string list;
  inversion_premises : string list; (* subjects of $_inversion_ *)
  hinvs : Atp_names.hinv list; (* the $_hinv_ names *)
}

val prn_atp_info : atp_info -> string

(* Whether the prover's output file announces a proof; [proved] is the grep
   pattern of the announcement, by default a proof's SZS status. *)
val proof_found : ?proved:string -> string (* file name *) -> bool

(* What the proof in the output file used. *)
val extract_eprover_data : string (* file name *) -> atp_info
val extract_vampire_data : string (* file name *) -> atp_info
val extract_z3_data : string (* file name *) -> atp_info
val extract_cvc5_data : string (* file name *) -> atp_info

type prover
val vampire : prover
val z3 : prover
val eprover : prover
val cvc5 : prover
(* cvc5 with --enum-inst --trigger-sel=max, enabled with CVC5; only [predict
   ~only] runs it *)
val cvc5max : prover
(* whether the user option enabling the prover is set *)
val prover_enabled : prover -> bool

(* The result writes the problem in a given format; it translates the problem
   once, when first applied. *)
val write_atp : hhdef list (* filtered deps *) ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) ->
  Tptp_out.format -> out_channel -> unit
(* Translates the problem once and writes it to each file, in the format
   paired with it. *)
val write_atp_files : (Tptp_out.format * string (* file name *)) list ->
  hhdef list (* filtered deps *) ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) -> unit

val minimize : atp_info ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) ->
  atp_info

(* Runs the enabled ATPs, or only [only] if given, and returns the name of the
   one that succeeded together with what it used.  Reporting is left to the
   caller: the greedy schedule runs each prover in a forked child, so only the
   parent knows which result was actually taken. *)
val predict : ?only:prover -> hhdef list (* filtered deps *) -> hhdef list (* hyps *) ->
  hhdef list (* all deps *) -> hhdef (* goal *) ->
  string (* prover that succeeded *) * atp_info

(* Detect ATPs and set the hammer options in opt.ml (?_enabled)
   accordingly. Returns true if at least one prover found, false
   otherwise. *)
val detect : unit -> bool
