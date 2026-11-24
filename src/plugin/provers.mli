open Hh_term

(* info about what the ATP used in the proof *)
type atp_info = {
  status : Atp_names.szs_status; (* the accepted status of the output the rest is read from *)
  deps : string list; (* dependencies: lemmas, theorems *)
  defs : string list; (* definitions (non-propositional) *)
  typings : string list;
  cases : string list;
  inversions : string list; (* inversion hints *)
  injections : string list;
  discrims : (string * string) list;
  types : string list; (* (co)inductive types *)
  owners : string list; (* candidate owners: premises, hypotheses, locals *)
  typed_names : string list; (* bare premises and subjects of $_typeof_ axioms *)
  inversion_premises : string list; (* families of the $_inversion_ axioms *)
  hinvs : Atp_names.hinv list; (* the hypotheses the local facts inverted *)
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

val write_atp : out_channel -> hhdef list (* filtered deps *) ->
  hhdef list (* hyps *) -> hhdef list (* all deps *) -> hhdef (* goal *) -> unit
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
