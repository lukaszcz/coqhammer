open Hammer_lib

(* No initial-letter test applies: qualified Rocq names and locals can start
   with a Unicode letter. *)
let is_reserved_name s =
  s = "" || s.[0] = '$' || s = "HAMMER_GOAL"
  || Hhlib.string_begins_with s "_HAMMER_"

let drop_reserved lst = List.filter (fun s -> not (is_reserved_name s)) lst

let remove_duplicates = Hhlib.sort_uniq Stdlib.compare

let get_deps lst = drop_reserved lst

(* Drop the suffix a split axiom carries: $_def_c$conj -> c *)
let strip_dollar_suffix s =
  try
    let i = String.index s '$' in
    if i > 0 then String.sub s 0 i else s
  with Not_found -> s

(* The type a case axiom is about, with any number of $_case_ prefixes peeled
   off, or "$none" when the name carries no subject. *)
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
  drop_reserved (prefixed_subjects prefix (fun s -> Some (subject s)) lst)

let get_defs lst =
  remove_duplicates (get_prefixed "$_def_" strip_dollar_suffix lst)

let get_typings lst =
  remove_duplicates (get_prefixed "$_typeof_" strip_dollar_suffix lst)

let get_cases lst =
  remove_duplicates (get_prefixed "$_case_" case_name_subject lst)

type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }

let hinv_prefix = "$_hinv_"

let hinv_name h =
  hinv_prefix ^ String.concat "$" (h.hinv_owner :: h.hinv_ind :: h.hinv_eqs)

let is_hinv_name s = Hhlib.string_begins_with s hinv_prefix

let get_hinvs lst =
  Hhlib.sort_uniq Stdlib.compare
    (prefixed_subjects hinv_prefix
       (fun s ->
          (* Hypothesis and inductive names contain no '$'. *)
          match String.split_on_char '$' s with
          | owner :: ind :: eqs ->
             Some { hinv_owner = owner; hinv_ind = ind; hinv_eqs = eqs }
          | _ ->
             None)
       lst)

(* The subjects of the names carrying [prefix], with any split suffix
   stripped. *)
let stripped_subjects prefix lst =
  prefixed_subjects prefix (fun s -> Some (strip_dollar_suffix s)) lst

let get_inversion_premises lst =
  remove_duplicates (get_prefixed "$_inversion_" strip_dollar_suffix lst)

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

let get_owners lst =
  (* A bare premise name carries no "$_" prefix; every prefixed name begins
     with '$' and is dropped as reserved. *)
  remove_duplicates
    (drop_reserved
       (lst
        @ stripped_subjects "$_typeof_" lst
        @ stripped_subjects "$_def_" lst
        @ List.concat_map (fun h -> h.hinv_owner :: h.hinv_eqs)
            (get_hinvs lst)))

let get_injections lst = get_prefixed "$_inj_" (fun s -> s) lst

let get_constructor_code_types lst =
  prefixed_subjects "$_ctor_code_"
    (fun s ->
       match String.index_opt s '$' with
       | Some stop when 0 < stop && stop + 1 < String.length s ->
          Some (String.sub s 0 stop)
       | _ -> None)
    lst

let get_types ~head lst =
  let first_type s =
    Option.map (fun stop -> String.sub s 0 stop) (String.index_opt s '$')
  in
  let subjects =
    stripped_subjects "$_inversion_" lst
    @ prefixed_subjects "$_inj_" (fun s -> Some s) lst
    @ prefixed_subjects "$_discrim_" first_type lst
    @ prefixed_subjects "$_case_" (fun s -> Some (case_name_subject s)) lst
  in
  remove_duplicates
    (drop_reserved
       (get_constructor_code_types lst
        @ List.filter_map head subjects))

let get_discrims lst =
  List.filter
    (fun (x, y) -> not (is_reserved_name x || is_reserved_name y))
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
