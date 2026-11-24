(* The configuration of the evaluation hook [hammer_hook]: its mode, read from
   the first line of coqhammer.opt in the current directory, and the premise
   cells it works on, read from the environment variable named by
   [cells_variable].  The parsing needs nothing from Rocq, so that it can be
   exercised by a plain OCaml unit test (tests/unit).  Every parser raises
   [HammerError] with a message naming what it rejects. *)

type mode = Check | Gen_atp | Reconstr | Prove | Census

(* With [introduced], the hook runs its action on the goal after [intros] and
   restores the goal afterwards. *)
type t = { mode : mode; introduced : bool }

(* A premise selector and the number of premises it selects. *)
type cell = string * int

(* [<selector>-<count>], as the directories of the hook's files name it. *)
val cell_name : cell -> string

(* Every cell the hook knows, in the order it uses them by default: knn, then
   nbayes, each with 32, 64, 128, 256 and 1024 premises. *)
val all_cells : cell list

(* The first line of coqhammer.opt: [<mode>] or [<mode> intros], the words
   separated by blanks, with [<mode>] one of check, gen-atp, reconstr, prove
   and census. *)
val parse_mode_line : string -> t

(* COQHAMMER_HOOK_CELLS *)
val cells_variable : string

(* The cells the value of [cells_variable] names, in the given order: a
   blank-separated list of distinct names of [all_cells], at least one.  An
   unset variable ([None]) means [all_cells]. *)
val parse_cells : string option -> cell list
