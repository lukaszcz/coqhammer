open Hammer_lib
open Hammer_errors

type mode = Check | Gen_atp | Reconstr | Prove | Census

type t = { mode : mode; introduced : bool }

type cell = string * int

let cell_name (selector, count) = selector ^ "-" ^ string_of_int count

let all_cells =
  List.concat_map
    (fun selector -> List.map (fun count -> (selector, count)) [32; 64; 128; 256; 1024])
    ["knn"; "nbayes"]

let modes =
  [("check", Check); ("gen-atp", Gen_atp); ("reconstr", Reconstr); ("prove", Prove);
   ("census", Census)]

let words = Hhlib.words (function ' ' | '\t' | '\r' | '\n' -> true | _ -> false)

let parse_mode_line line =
  let mode_of_word w =
    match List.assoc_opt w modes with
    | Some mode -> mode
    | None ->
       raise (HammerError ("Unknown mode " ^ w ^ " in coqhammer.opt; expected one of: " ^
                             String.concat ", " (List.map fst modes) ^ "."))
  in
  match words line with
  | [w] -> { mode = mode_of_word w; introduced = false }
  | [w; "intros"] -> { mode = mode_of_word w; introduced = true }
  | _ ->
     raise (HammerError ("Malformed first line of coqhammer.opt: \"" ^ String.escaped line ^
                           "\"; expected \"<mode>\" or \"<mode> intros\"."))

let cells_variable = "COQHAMMER_HOOK_CELLS"

let parse_cells = function
  | None -> all_cells
  | Some value ->
     let cell_of_word w =
       match List.find_opt (fun cell -> cell_name cell = w) all_cells with
       | Some cell -> cell
       | None ->
          raise (HammerError ("Invalid cell " ^ w ^ " in " ^ cells_variable ^ "; expected one of: " ^
                                String.concat ", " (List.map cell_name all_cells) ^ "."))
     in
     let add cells w =
       let cell = cell_of_word w in
       if List.mem cell cells then
         raise (HammerError ("Duplicate cell " ^ w ^ " in " ^ cells_variable ^ "."));
       cell :: cells
     in
     match List.rev (List.fold_left add [] (words value)) with
     | [] ->
        raise (HammerError (cells_variable ^ " is set but names no cell; unset it to use every cell."))
     | cells -> cells
