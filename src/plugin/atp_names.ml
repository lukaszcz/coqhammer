open Hammer_lib

type szs_status = Theorem | ContradictoryAxioms

let string_of_szs_status = function
  | Theorem -> "Theorem"
  | ContradictoryAxioms -> "ContradictoryAxioms"

let szs_success_statuses = [Theorem; ContradictoryAxioms]

let szs_success_of_line ln =
  let body =
    if ln <> "" && (ln.[0] = '#' || ln.[0] = '%') then
      String.sub ln 1 (String.length ln - 1)
    else
      ln
  in
  match Hhlib.words (function ' ' | '\t' | '\r' -> true | _ -> false) body with
  | "SZS" :: "status" :: token :: _ ->
     List.find_opt (fun st -> string_of_szs_status st = token)
       szs_success_statuses
  | _ -> None

let is_alpha = function 'A'..'Z'|'a'..'z'|'_' -> true | _ -> false

let is_good_dep s = String.length s > 0 && is_alpha (String.get s 0) && not (Hhlib.string_begins_with s "_HAMMER_")

let remove_duplicates = Hhlib.sort_uniq Stdlib.compare

let get_deps lst = List.filter is_good_dep lst

let strip_dollar_suffix s =
  try
    let i = String.index s '$' in
    if i > 0 then String.sub s 0 i else s
  with Not_found -> s

let case_name_subject s =
  let rec peel s =
    if Hhlib.string_begins_with s "$_case_" then
      peel (String.sub s 7 (String.length s - 7))
    else
      s
  in
  let s = peel s in
  try
    let i = String.index s '$' in
    if i > 0 then String.sub s 0 i else "$none"
  with Not_found -> "$none"

(* Keep the names carrying [prefix], strip it, and recover what each one is
   about with [subject], which may reject the name. *)
let prefixed_subjects prefix subject lst =
  let n = String.length prefix in
  List.filter_map
    (fun s ->
       if Hhlib.string_begins_with s prefix then
         subject (String.sub s n (String.length s - n))
       else
         None)
    lst

(* Keep the names carrying [prefix], strip it, and recover the constant behind
   each one with [subject]. *)
let get_prefixed prefix subject lst =
  List.filter is_good_dep
    (prefixed_subjects prefix (fun s -> Some (subject s)) lst)

let get_defs lst =
  remove_duplicates (get_prefixed "$_def_" strip_dollar_suffix lst)

let get_typings lst =
  remove_duplicates (get_prefixed "$_typeof_" strip_dollar_suffix lst)

let get_cases lst =
  remove_duplicates (get_prefixed "$_case_" case_name_subject lst)

type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }

let hinv_name h =
  "$_hinv_" ^ String.concat "$" (h.hinv_owner :: h.hinv_ind :: h.hinv_eqs)

let get_hinvs lst =
  Hhlib.sort_uniq Stdlib.compare
    (prefixed_subjects "$_hinv_"
       (fun s ->
          (* Hypothesis and inductive names contain no '$'. *)
          match String.split_on_char '$' s with
          | owner :: ind :: eqs when not (List.mem "" (owner :: ind :: eqs)) ->
             Some { hinv_owner = owner; hinv_ind = ind; hinv_eqs = eqs }
          | _ ->
             None)
       lst)

let is_reserved_name s =
  s = "" || s.[0] = '$' || s = "HAMMER_GOAL"
  || Hhlib.string_begins_with s "_HAMMER_"

let drop_reserved lst = List.filter (fun s -> not (is_reserved_name s)) lst

(* The subjects of the names carrying [prefix], with any split suffix
   stripped.  No initial-letter filter applies: qualified Rocq names and
   locals can start with a Unicode letter. *)
let stripped_subjects prefix lst =
  prefixed_subjects prefix (fun s -> Some (strip_dollar_suffix s)) lst

let get_inversion_premises lst =
  remove_duplicates (drop_reserved (stripped_subjects "$_inversion_" lst))

let get_inversions lst =
  remove_duplicates
    (get_inversion_premises lst
     @ drop_reserved (List.map (fun h -> h.hinv_ind) (get_hinvs lst)))

let inversion_hints ~block hinvs hints =
  let local = List.map (fun h -> h.hinv_ind) hinvs in
  List.rev
    (List.fold_left
       (fun kept x -> if List.mem x kept then kept else x :: kept)
       []
       (List.concat_map
          (fun x -> if List.mem x local then x :: block x else [x])
          hints))

let get_typed_names lst =
  (* A bare premise name carries no "$_" prefix; every prefixed name begins
     with '$' and is dropped as reserved. *)
  remove_duplicates (drop_reserved (lst @ stripped_subjects "$_typeof_" lst))

let get_owners lst =
  remove_duplicates
    (get_typed_names lst
     @ drop_reserved
         (stripped_subjects "$_def_" lst
          @ List.concat_map (fun h -> h.hinv_owner :: h.hinv_eqs)
              (get_hinvs lst)))

let get_injections lst = get_prefixed "$_inj_" (fun s -> s) lst

let get_constructor_code_types lst =
  let prefix = "$_ctor_code_" in
  let start = String.length prefix in
  List.filter_map
    (fun s ->
       if Hhlib.string_begins_with s prefix then
         match String.index_from_opt s start '$' with
         | Some stop when start < stop && stop + 1 < String.length s ->
            (* Qualified Rocq names can start with a Unicode letter. *)
            Some (String.sub s start (stop - start))
         | _ -> None
       else
         None)
    lst

let get_discrims lst =
  List.filter (fun (x, y) -> is_good_dep x && is_good_dep y)
    (List.map
       begin fun s ->
         let s = String.sub s 10 (String.length s - 10) in
         let i = String.index s '$' in
         let s1 = String.sub s 0 i
         and s2 = String.sub s (i + 1) (String.length s - i - 1)
         in
         (s1, s2)
       end
       (List.filter (fun s -> Hhlib.string_begins_with s "$_discrim_") lst))
