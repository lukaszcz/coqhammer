open Hammer_lib
open Hammer_errors
open Hh_term
open Atp_names

(* info about what the ATP used in the proof *)
type atp_info = {
  deps : string list; (* dependencies: lemmas, theorems *)
  defs : string list; (* definitions (non-propositional) *)
  typings : string list;
  cases : string list;
  inversions : string list; (* inversion hints *)
  types : string list; (* (co)inductive types *)
  owners : string list; (* candidate owners: premises, hypotheses, locals *)
  inversion_premises : string list; (* families of the $_inversion_ axioms *)
  hinvs : Atp_names.hinv list; (* the hypotheses the local facts inverted *)
}

(******************************************************************************)

(* Raised when a line that has already been recognised as carrying a premise
   name cannot be parsed.  That is always a bug in the parser rather than a
   property of the proof, so it must reach the user instead of being skipped
   with the line: a parser that silently drops names turns its own breakage
   into what looks like a weak translation.  Failing to recognise a line as
   carrying a name at all is a different matter and stays caught, since the
   provers interleave other output with their proofs. *)
exception Parse_error of string

(* Reverse the encoding tptp_out applies to a premise name: a prime is written
   ~q, a literal tilde ~t, and every other byte outside the safe printable-ASCII
   range (notably the non-ASCII bytes of a Unicode identifier) is written ~ then
   two lowercase hex digits, so that the emitted single-quoted atom needs no
   TPTP backslash escape (which z3_tptp rejects and EProver mangles) and carries
   no byte z3_tptp refuses.  A tilde that opens no known escape is kept as-is, so
   a name that never went through the encoder passes through unchanged. *)
let hex_digit c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | _ -> -1
let decode_thm_name s =
  let n = String.length s in
  let buf = Buffer.create n in
  let rec go i =
    if i >= n then
      Buffer.contents buf
    else if s.[i] = '~' && i + 1 < n then
      match s.[i + 1] with
      | 'q' -> Buffer.add_char buf '\''; go (i + 2)
      | 't' -> Buffer.add_char buf '~'; go (i + 2)
      | _ when i + 2 < n && hex_digit s.[i + 1] >= 0 && hex_digit s.[i + 2] >= 0 ->
          Buffer.add_char buf
            (Char.chr (hex_digit s.[i + 1] * 16 + hex_digit s.[i + 2]));
          go (i + 3)
      | _ -> Buffer.add_char buf '~'; go (i + 1)
    else
      begin
        Buffer.add_char buf s.[i];
        go (i + 1)
      end
  in
  go 0

(* Read the single-quoted atom that opens at ln.[i].  The emitted atom carries
   no backslash escape and no embedded quote, so the first quote closes it; the
   prime, encoded as ~q, is restored by decode_thm_name afterwards. *)
let read_quoted_atom ln i =
  let n = String.length ln in
  let buf = Buffer.create 32 in
  let rec scan i =
    if i >= n then
      raise (Parse_error ln)
    else if ln.[i] = '\'' then
      Buffer.contents buf
    else
      begin
        Buffer.add_char buf ln.[i];
        scan (i + 1)
      end
  in
  decode_thm_name (scan (i + 1))

(* CVC5 is asked for an unsat core rather than a proof, and prints one
   assertion name per line.  tptp_out names every assertion |'NAME'|: the TPTP
   atom inside SMT-LIB quotes, which CVC5 keeps since the prime makes the name
   no simple symbol. *)
let core_atom_of_line ln =
  if Hhlib.string_begins_with ln "|'" then
    read_quoted_atom ln 1
  else
    raise (Parse_error ln)

(* EProver and Vampire print a proof, where the premise name is the second
   argument of the trailing file(SOURCE, NAME).  Both forms of NAME occur:
   EProver always quotes it, while Vampire quotes only when TPTP requires it
   and writes e.g. file('...p',beq_refl) otherwise.  Reading only quoted atoms
   would take the source path for the name of every unquoted premise, and
   slicing to the last quote drops them instead. *)
let axiom_name_of_line ln =
  let n = String.length ln in
  let start =
    match String.rindex_opt ln ',' with
    | Some i -> ref (i + 1)
    | None -> raise (Parse_error ln)
  in
  while !start < n && (ln.[!start] = ' ' || ln.[!start] = '\t') do incr start done;
  if !start >= n then
    raise (Parse_error ln)
  else if ln.[!start] = '\'' then
    read_quoted_atom ln !start
  else
    let stop = ref !start in
    while !stop < n && ln.[!stop] <> ')' && ln.[!stop] <> ',' do incr stop done;
    let name = String.trim (String.sub ln !start (!stop - !start)) in
    if name = "" then raise (Parse_error ln) else name

(* The head of the type of the declaration [s] in Defhash. *)
let type_head s =
  try
    match
      Coq_typing.get_type_app_target (Coqterms.coqdef_type (Defhash.find s))
    with
    | Coqterms.Const(x) -> Some x
    | _ -> None
  with e when recoverable e ->
    None

let get_atp_info names =
  { deps = get_deps names; defs = get_defs names; typings = get_typings names;
    cases = get_cases names; inversions = get_inversions names;
    types = get_types ~head:type_head names; owners = get_owners names;
    inversion_premises = get_inversion_premises names;
    hinvs = get_hinvs names }

let prn_atp_info info =
  let drop_prefixes x =
    Hhlib.drop_prefix
      (Hhlib.drop_prefix (Hhlib.drop_prefix x "Top.") "Corelib.")
      "Stdlib."
  in
  let prn_section (label, lst) =
    match lst with
    | [] -> ""
    | h :: t ->
       "- " ^ label ^ ": " ^ List.fold_right (fun x a -> x ^ ", " ^ a) t h
  in
  let names lst = List.map drop_prefixes lst in
  let prn_hinv h =
    String.concat " "
      ((h.hinv_owner ^ ":") :: drop_prefixes h.hinv_ind :: h.hinv_eqs)
  in
  let sections =
    [ ("dependencies", names info.deps); ("definitions", names info.defs);
      ("inversions", names info.inversions); ("cases", names info.cases) ] @
    (if !Opt.debug_mode then
       [ ("owners", names info.owners);
         ("inversion premises", names info.inversion_premises);
         ("local facts", List.map prn_hinv info.hinvs) ]
     else
       [])
  in
  String.concat "\n"
    (List.filter (fun s -> s <> "") (List.map prn_section sections))

module StringMap = Map.Make(String)

let get_atp_deps deps =
  let deps_map =
    List.fold_left (fun a x -> StringMap.add (get_hhdef_name x) x a) StringMap.empty deps
  in
  fun info ->
    List.map (fun x -> StringMap.find x deps_map)
      (List.sort_uniq Stdlib.compare
         (List.filter (fun x -> StringMap.mem x deps_map)
            (info.deps @ info.defs @ info.typings @ info.types
             @ info.inversion_premises)))

(******************************************************************************)

let proof_found ?(proved = "SZS status (Theorem|ContradictoryAxioms)") outfile =
  Sys.command ("grep -q -s -E " ^ Filename.quote proved ^ " " ^ Filename.quote outfile) = 0

(* [proved] as for [proof_found] *)
let invoke_prover ?proved prover_name cmd outfile =
  if !Opt.debug_mode then
    Msg.info cmd;
  let tm = Unix.gettimeofday ()
  in
  let ret = Sys.command cmd
  in
  if ret = 0 then
    proof_found ?proved outfile
  else if ret <> 137 && Unix.gettimeofday () -. tm <= 1. then (* the second branch is a hack *)
    begin
      Msg.error ("Error running " ^ prover_name ^ ".");
      if !Opt.debug_mode then
        begin
          Msg.info ("Return code: " ^ string_of_int ret);
          Msg.info ("See '" ^ Opt.error_log_file () ^ "' for the error output.")
        end;
      false
    end
  else
    false

let call_eprover infile outfile =
  let tmt = string_of_int !Opt.atp_timelimit in
  let tmt2 = string_of_int (!Opt.atp_timelimit + 1) in
  let cmd =
    "htimeout " ^ tmt2 ^ " eprover -s --cpu-limit=" ^ tmt ^ " --auto-schedule -R --print-statistics -p --tstp-format \"" ^ infile ^ "\" " ^ Opt.stderr_redirect () ^ " | grep \"file[(]'\\|[#%] SZS\" > \"" ^ outfile ^ "\""
  in
  invoke_prover "eprover" cmd outfile

let extract_eprover_data outfile =
  try
    let ic = open_in outfile
    in
    let names =
      Fun.protect ~finally:(fun () -> close_in_noerr ic)
        begin fun () ->
          let rec pom acc =
            try
              let ln = input_line ic in
              let c = String.get ln 0 in
              if c = '#' || c = '%' then
                pom acc
              else if String.sub ln ((String.index ln ',') + 2) 5 = "axiom" then
                pom (axiom_name_of_line ln :: acc)
              else
                pom acc
            with
            | End_of_file ->
               acc
            (* One unreadable name must not discard the rest of a found proof. *)
            | Not_found | Invalid_argument(_) ->
               pom acc
          in
          pom []
        end
    in
    get_atp_info names
  with
  | Parse_error ln ->
     raise (HammerError
              ("Failed to parse a premise name in EProver output: " ^ ln))
  | _ ->
    raise (HammerError "Failed to extract EProver data")

type z3_binary = Z3Tptp | Z3

let z3_binary = ref Z3Tptp

let z3_name = function
  | Z3Tptp -> "z3_tptp"
  | Z3 -> "z3"

let z3_call_args bin infile =
  let tmt = string_of_int !Opt.atp_timelimit in
  match bin with
  | Z3Tptp -> "-c -t:" ^ tmt ^ " -file:" ^ Filename.quote infile
  | Z3 ->
     "-tptp -t:" ^ string_of_int (!Opt.atp_timelimit * 1000) ^
       " " ^ Filename.quote infile

let call_z3 infile outfile =
  let tmt2 = string_of_int (!Opt.atp_timelimit + 1) in
  let bin = !z3_binary in
  let cmd =
    "htimeout " ^ tmt2 ^ " " ^ z3_name bin ^ " " ^ z3_call_args bin infile ^
      " " ^ Opt.stderr_redirect () ^ " > " ^ Filename.quote outfile
  in
  invoke_prover (z3_name bin) cmd outfile

let extract_z3_data outfile =
  try
    let ic = open_in outfile
    in
    let names =
      Fun.protect ~finally:(fun () -> close_in_noerr ic)
        begin fun () ->
          ignore (input_line ic);
          let ln = String.trim (input_line ic) in
          let s = String.sub ln 13 (String.length ln - 2 - 13) in
          List.map decode_thm_name (Str.split (Str.regexp "'| |'") s)
        end
    in
    get_atp_info names
  with
  | Parse_error ln ->
     raise (HammerError
              ("Failed to parse a premise name in Z3 output: " ^ ln))
  | _ ->
    raise (HammerError "Failed to extract Z3 data")

let call_vampire infile outfile =
  let tmt = string_of_int !Opt.atp_timelimit in
  let tmt2 = string_of_int (!Opt.atp_timelimit + 1) in
  let cmd =
    "htimeout " ^ tmt2 ^ " vampire --mode casc -t " ^ tmt ^ " --proof tptp --output_axiom_names on " ^ infile ^ " " ^ Opt.stderr_redirect () ^ " | grep \"file[(]'\\|% SZS\" > " ^ outfile
  in
  invoke_prover "vampire" cmd outfile

let extract_vampire_data outfile =
  try
    let ic = open_in outfile
    in
    let names =
      Fun.protect ~finally:(fun () -> close_in_noerr ic)
        begin fun () ->
          let rec pom acc =
            try
              let ln = input_line ic in
              if String.get ln 0 = '%' then
                pom acc
              else
                let name = axiom_name_of_line ln in
                if name <> "HAMMER_GOAL" then
                  pom (name :: acc)
                else
                  pom acc
            with
            | End_of_file ->
               acc
            | Not_found | Invalid_argument(_) ->
               pom acc
          in
          pom []
        end
    in
    get_atp_info names
  with
  | Parse_error ln ->
     raise (HammerError
              ("Failed to parse a premise name in Vampire output: " ^ ln))
  | _ ->
    raise (HammerError "Failed to extract Vampire data")

(* cvc5's --tlimit aborts it with a core dump; --tlimit-per answers unknown
   instead, but can be overrun, so htimeout is the real bound.  [opts] are
   the options of the strategy beyond these. *)
let call_cvc5 opts infile outfile =
  let tmt2 = string_of_int (!Opt.atp_timelimit + 1) in
  let cmd =
    "htimeout " ^ tmt2 ^ " cvc5 --tlimit-per=" ^ string_of_int (!Opt.atp_timelimit * 1000) ^
      " " ^ String.concat " " ("--dump-unsat-cores" :: opts) ^ " " ^
      Filename.quote infile ^ " " ^ Opt.stderr_redirect () ^ " > " ^ Filename.quote outfile
  in
  invoke_prover ~proved:"^unsat$" "cvc5" cmd outfile

(* The unsat core is the block of names from the first line ( to the line ) *)
let extract_cvc5_data outfile =
  try
    let ic = open_in outfile in
    let names =
      Fun.protect ~finally:(fun () -> close_in_noerr ic)
        begin fun () ->
          while String.trim (input_line ic) <> "(" do () done;
          let rec pom acc =
            let ln = String.trim (input_line ic) in
            if ln = ")" then acc else pom (core_atom_of_line ln :: acc)
          in
          pom []
        end
    in
    get_atp_info names
  with
  | Parse_error ln ->
     raise (HammerError
              ("Failed to parse a premise name in CVC5 output: " ^ ln))
  | _ ->
    raise (HammerError "Failed to extract CVC5 data")

(******************************************************************************)

(* each prover with the user option enabling it and the format of the problem
   it reads *)
type prover =
  bool ref * string * Tptp_out.format * (string -> string -> bool) * (string -> atp_info)

let vampire = (Opt.vampire_enabled, "Vampire", Tptp_out.Tptp, call_vampire, extract_vampire_data)
let z3 = (Opt.z3_enabled, "Z3", Tptp_out.Tptp, call_z3, extract_z3_data)
let eprover = (Opt.eprover_enabled, "EProver", Tptp_out.Tptp, call_eprover, extract_eprover_data)
let cvc5 = (Opt.cvc5_enabled, "CVC5", Tptp_out.Smtlib, call_cvc5 [], extract_cvc5_data)
let cvc5max =
  (Opt.cvc5_enabled, "CVC5-max-triggers", Tptp_out.Smtlib,
   call_cvc5 ["--enum-inst"; "--trigger-sel=max"], extract_cvc5_data)

let prover_enabled ((enabled, _, _, _, _) : prover) = !enabled

(* the provers run when no single one is asked for: cvc5max is a strategy of
   the greedy schedule only *)
let provers = [vampire; z3; eprover; cvc5]

let remove_files files =
  if not !Opt.debug_mode then
    List.iter (fun f -> if Sys.file_exists f then Sys.remove f) files

let call_prover (enabled, pname, fmt, call, extract) base ofname cont =
  let clean () = remove_files [ofname] in
  if !enabled then
    try
      begin
        if !Opt.debug_mode || !Opt.gs_mode = 0 then
          Msg.info ("Running " ^ pname ^ "...");
        if call (base ^ Tptp_out.extension fmt) ofname then
          begin
            let info = extract ofname in
            clean ();
            (pname, info)
          end
        else
          begin
            if !Opt.debug_mode || !Opt.gs_mode = 0 then
              Msg.info (pname ^ " failed");
            clean ();
            cont ()
          end
      end
    with e ->
      clean ();
      raise e
  else
    cont ()

let call_provers provers base ofname =
  let rec pom lst =
    match lst with
    | [] -> raise (HammerFailure "ATPs failed to find a proof")
    | h :: t -> call_prover h base ofname (fun () -> pom t)
  in
  pom provers

let call_provers_par provers base ofname =
  (* Allocate the debug log in the parent so that the forked workers
     below all append to the same file. *)
  if !Opt.debug_mode then
    ignore (Opt.error_log_file ());
  let jobs =
    List.map
      begin fun ((_, pname, _, _, _) as h) _ ->
        call_prover h base (ofname ^ "." ^ pname) (fun () -> Unix._exit 1)
      end
      provers
  in
  let time = float_of_int !Opt.atp_timelimit
  in
  match Parallel.run_parallel time jobs with
  | None -> raise (HammerFailure "ATPs failed to find a proof")
  | Some x -> x

(* [call_provers] in a child, so that an interrupt stops the prover.  Each
   prover keeps its own time limit. *)
let call_provers_seq provers base ofname =
  match
    Parallel.run_parallel infinity [fun _ -> call_provers provers base ofname]
  with
  | None -> raise (HammerFailure "ATPs failed to find a proof")
  | Some x -> x

(******************************************************************************)
(* Main functions *)

let prepare_atp deps1 hyps deps goal =
  let name = Hh_term.get_hhdef_name goal in
  let depnames = List.map Hh_term.get_hhdef_name (hyps @ deps1) in
  (* Every ATP problem owns its translation state.  In particular, premise
     growth or minimization must not reuse anonymous lifts and side-axiom
     bundles created for an earlier problem in the same Rocq process.

     Measured cost of discarding that state, on the POPLMark [scope_le_app_len]
     goal of [tests/plugin/premise_isolation.v] at 128 premises: when
     consecutive problems select DIFFERENT premise sets there is nothing to
     reuse and no measurable difference (15.6s either way for its four
     problems).  Repeating one problem ten times over -- the maximum a shared
     state could save -- costs 0.20s per repetition, about a fifth of a
     problem's preparation; the rest is premise selection, which this does not
     touch.  Retaining the state instead is not merely cheaper: it changes the
     problems.  The same file's growing selections then emit a 128-premise
     problem differing from the one a fresh process emits, which is the
     contamination [premise_isolation.vo] pins. *)
  (* [hyps] come innermost first ([Hammer_main.get_hyps]). *)
  Coq_transl.begin_problem (goal :: hyps @ deps)
    (List.map Hh_term.get_hhdef_name hyps);
  if !Opt.debug_mode || !Opt.gs_mode = 0 then
    Msg.info ("Translating the problem to FOL...");
  Coq_transl.retranslate (name :: depnames);
  name, depnames

let write_atp deps1 hyps deps goal =
  let problem = lazy (prepare_atp deps1 hyps deps goal) in
  fun fmt oc ->
    let name, depnames = Lazy.force problem in
    Coq_transl.output_problem fmt oc name depnames

let write_atp_files files deps1 hyps deps goal =
  let name, depnames = prepare_atp deps1 hyps deps goal in
  if !Opt.debug_mode then
    List.iter
      (fun (_, fname) ->
         Msg.info ("Writing translated problem to file '" ^ fname ^ "'..."))
      files;
  Coq_transl.write_problem files name depnames

(* Writes the problem, in the format of each enabled prover of [provers], to
   temporary files named [base] plus extension, and applies [f] to [base] and
   the name of the prover output file; the files are removed afterwards. *)
let with_problem_files provers deps1 hyps deps goal f =
  let base = Opt.temp_file "coqhammer" "" in
  let files =
    List.sort_uniq compare
      (List.filter_map
         (fun (enabled, _, fmt, _, _) ->
            if !enabled then Some (fmt, base ^ Tptp_out.extension fmt) else None)
         provers)
  in
  let ofname = base ^ ".out" in
  Fun.protect
    ~finally:(fun () -> remove_files (base :: ofname :: List.map snd files))
    (fun () ->
       (* [Opt.temp_file] reserves only [base]: create each problem file
          exclusively too, since outside an invocation directory (in debug
          mode) its name is predictable in the shared temp directory, and
          writing it must not follow a file planted there. *)
       List.iter
         (fun (_, fname) ->
            close_out
              (open_out_gen [Open_wronly; Open_creat; Open_excl] 0o600 fname))
         files;
       write_atp_files files deps1 hyps deps goal;
       f base ofname)

let minimize info hyps deps goal =
  if !Opt.debug_mode then
    Msg.info (prn_atp_info info);
  Msg.info "Minimizing dependencies...";
  let get_atp_deps = get_atp_deps deps
  in
  let rec pom pname1 info =
    let result =
      with_problem_files provers (get_atp_deps info) hyps deps goal
        begin fun base ofname ->
          let jobs =
            List.map
              begin fun ((_, pname, _, _, _) as h) _ ->
                if pname <> pname1 then
                  begin
                    let (pname2, info2) =
                      call_prover h base (ofname ^ "." ^ pname) (fun () -> Unix._exit 1)
                    in
                    if List.length info2.deps < List.length info.deps ||
                      List.length info2.defs < List.length info.defs
                    then
                      (pname2, info2)
                    else
                      Unix._exit 1
                  end
                else
                  Unix._exit 1
              end
              provers
          in
          let time = (float_of_int !Opt.atp_timelimit)
          in
          Parallel.run_parallel time jobs
        end
    in
    match result with
    | None ->
       if !Opt.debug_mode then
         begin
           if pname1 = "" then
             Msg.info "Minimization failed"
           else
             Msg.info "Minimization succeeded"
         end;
       info
    | Some (pname2, info2) -> pom pname2 info2
  in
  pom "" info

let predict ?only deps1 hyps deps goal =
  let call, provers =
    match only with
    | Some prover -> call_provers, [prover]
    | None -> (if !Opt.parallel_mode then call_provers_par else call_provers_seq), provers
  in
  with_problem_files provers deps1 hyps deps goal (call provers)

(******************************************************************************)

let detect_eprover () =
  if Parallel.command "eprover --version 2>&1 >/dev/null" = 0 then
    begin
      Msg.info "Eprover found";
      true
    end
  else
    begin
      Msg.info "Eprover not found";
      Opt.eprover_enabled := false;
      false
    end

let detect_vampire () =
  if Parallel.command "vampire --version 2>&1 >/dev/null" = 0 then
    begin
      Msg.info "Vampire found";
      true
    end
  else
    begin
      Msg.info "Vampire not found";
      Opt.vampire_enabled := false;
      false
    end

let command_succeeds cmd =
  Parallel.command (cmd ^ " >/dev/null 2>&1") = 0

let z3_supports_tptp bin =
  let fname = Opt.temp_file "coqhammer-z3-detect" ".p" in
  try
    let oc = open_out fname in
    output_string oc "fof(coqhammer_z3_detect, conjecture, $true).\n";
    close_out oc;
    let ret =
      Parallel.command
        (z3_name bin ^ " " ^ z3_call_args bin fname ^ " >/dev/null 2>&1")
    in
    Sys.remove fname;
    ret = 0
  with e ->
    begin
      try Sys.remove fname with _ -> ()
    end;
    if recoverable e then false else raise e

let detect_z3 () =
  if command_succeeds "z3_tptp -h" then
    begin
      z3_binary := Z3Tptp;
      Msg.info "Z3 found (z3_tptp)";
      true
    end
  else if command_succeeds "z3 -h" && z3_supports_tptp Z3 then
    begin
      z3_binary := Z3;
      Msg.info "Z3 found (z3 with TPTP support)";
      true
    end
  else
    begin
      Msg.info "Z3 not found";
      Opt.z3_enabled := false;
      false
    end

let detect_cvc5 () =
  if Parallel.command "cvc5 --version 2>&1 >/dev/null" = 0 then
    begin
      Msg.info "CVC5 found";
      true
    end
  else
    begin
      Msg.info "CVC5 not found";
      Opt.cvc5_enabled := false;
      false
    end

let detect () =
  let b1 = detect_eprover ()
  and b2 = detect_vampire ()
  and b3 = detect_z3 ()
  and b4 = detect_cvc5 ()
  in
  b1 || b2 || b3 || b4
