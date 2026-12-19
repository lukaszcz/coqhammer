open Hh_term

(* info about what the ATP used in the proof *)
type atp_info = {
  deps : string list; (* dependencies: lemmas, theorems *)
  defs : string list; (* definitions (non-propositional) *)
  typings : string list;
  cases : string list;
  inversions : string list;
  injections : string list;
  discrims : (string * string) list;
  types : string list; (* (co)inductive types *)
}

val prn_atp_info : atp_info -> string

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
