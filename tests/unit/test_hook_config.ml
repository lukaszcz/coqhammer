(* The parsing of the evaluation hook's configuration: the first line of
   coqhammer.opt and the value of COQHAMMER_HOOK_CELLS, with the message of
   every rejection. *)

open Hammer_lib.Hammer_errors

let failures = ref 0

let report label expected actual =
  incr failures;
  Printf.eprintf "FAIL %s: expected [%s], got [%s]\n" label expected actual

let show_mode = function
  | Hook_config.Check -> "check"
  | Hook_config.Gen_atp -> "gen-atp"
  | Hook_config.Reconstr -> "reconstr"
  | Hook_config.Prove -> "prove"
  | Hook_config.Census -> "census"

let show_config { Hook_config.mode; introduced } =
  show_mode mode ^ (if introduced then " intros" else "")

let show_cells cells = String.concat " " (List.map Hook_config.cell_name cells)

(* [parse input] gives the value [show] prints as [expected], or raises the
   [HammerError] whose message is [expected]. *)
let check label show parse input expected =
  let actual =
    try show (parse input) with
    | HammerError message -> message
  in
  if actual <> expected then report label expected actual

let check_line label line expected =
  check label show_config Hook_config.parse_mode_line line expected

let check_cells label value expected =
  check label show_cells Hook_config.parse_cells value expected

(* The splitting both parsers share: only the given characters separate
   words, and runs of them, leading and trailing ones included, give no empty
   word. *)
let () =
  let show = String.concat "|" in
  let words = Hammer_lib.Hhlib.words (fun c -> c = ',') in
  check "words" show words ",,a b,,c," "a b|c";
  check "no words" show words ",," ""

let every_cell =
  "knn-32 knn-64 knn-128 knn-256 knn-1024 nbayes-32 nbayes-64 nbayes-128 nbayes-256 nbayes-1024"

let () =
  check_line "check" "check" "check";
  check_line "gen-atp" "gen-atp" "gen-atp";
  check_line "reconstr" "reconstr" "reconstr";
  check_line "prove" "prove" "prove";
  check_line "census" "census" "census";
  check_line "introduced census" "census intros" "census intros";
  check_line "introduced" "gen-atp intros" "gen-atp intros";
  check_line "introduced check" "check intros" "check intros";
  check_line "blanks" " reconstr\t intros \r" "reconstr intros";
  check_line "unknown mode" "gen"
    "Unknown mode gen in coqhammer.opt; expected one of: check, gen-atp, reconstr, prove, census.";
  check_line "intros alone" "intros"
    "Unknown mode intros in coqhammer.opt; expected one of: check, gen-atp, reconstr, prove, census.";
  check_line "unknown introduced mode" "Gen-atp intros"
    "Unknown mode Gen-atp in coqhammer.opt; expected one of: check, gen-atp, reconstr, prove, census.";
  check_line "extra word" "gen-atp intros now"
    "Malformed first line of coqhammer.opt: \"gen-atp intros now\"; expected \"<mode>\" or \"<mode> intros\".";
  check_line "second word not intros" "gen-atp intro"
    "Malformed first line of coqhammer.opt: \"gen-atp intro\"; expected \"<mode>\" or \"<mode> intros\".";
  check_line "empty line" ""
    "Malformed first line of coqhammer.opt: \"\"; expected \"<mode>\" or \"<mode> intros\".";
  check_line "blank line" "\t"
    "Malformed first line of coqhammer.opt: \"\\t\"; expected \"<mode>\" or \"<mode> intros\"."

let () =
  let expected_cells =
    "expected one of: knn-32, knn-64, knn-128, knn-256, knn-1024, nbayes-32, \
     nbayes-64, nbayes-128, nbayes-256, nbayes-1024."
  in
  check_cells "unset" None every_cell;
  check_cells "default order" (Some every_cell) every_cell;
  check_cells "three cells" (Some "knn-32 knn-128 knn-1024") "knn-32 knn-128 knn-1024";
  check_cells "given order" (Some "\tnbayes-64  knn-32\n") "nbayes-64 knn-32";
  check_cells "unknown count" (Some "knn-32 knn-33")
    ("Invalid cell knn-33 in COQHAMMER_HOOK_CELLS; " ^ expected_cells);
  check_cells "unknown selector" (Some "rforest-32")
    ("Invalid cell rforest-32 in COQHAMMER_HOOK_CELLS; " ^ expected_cells);
  check_cells "padded count" (Some "knn-032")
    ("Invalid cell knn-032 in COQHAMMER_HOOK_CELLS; " ^ expected_cells);
  check_cells "comma-separated" (Some "knn-32,knn-64")
    ("Invalid cell knn-32,knn-64 in COQHAMMER_HOOK_CELLS; " ^ expected_cells);
  check_cells "duplicate" (Some "knn-32 nbayes-32 knn-32")
    "Duplicate cell knn-32 in COQHAMMER_HOOK_CELLS.";
  check_cells "empty" (Some "")
    "COQHAMMER_HOOK_CELLS is set but names no cell; unset it to use every cell.";
  check_cells "blank" (Some " \t")
    "COQHAMMER_HOOK_CELLS is set but names no cell; unset it to use every cell."

let () =
  if !failures > 0 then
    begin
      Printf.eprintf "%d hook configuration check(s) failed\n" !failures;
      exit 1
    end
  else
    print_endline "hook configuration checks passed"
