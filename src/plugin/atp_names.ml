open Hammer_lib

(* The prefixes that both a builder and a parser below use. *)
let def_prefix = "$_def_"
let typeof_prefix = "$_typeof_"
let inversion_prefix = "$_inversion_"
let inj_prefix = "$_inj_"
let discrim_prefix = "$_discrim_"
let ctor_bit_prefix = "$_ctor_bit_"
let ctor_code_prefix = "$_ctor_code_"
let case_prefix = "$_case_"
let lam_prefix = "$_lam_"
let type_prefix = "$_type_"
let hinv_prefix = "$_hinv_"

let suffixed name suffix = name ^ "$" ^ suffix

let def_name c = def_prefix ^ c
let typeof_name c = typeof_prefix ^ c
let tydef_name c = "$_tydef_" ^ c
let inversion_name ind = inversion_prefix ^ ind
let inj_name ctor = inj_prefix ^ ctor
let discrim_name ctor1 ctor2 = suffixed (discrim_prefix ^ ctor1) ctor2
let ctor_code_name ind ctor = suffixed (ctor_code_prefix ^ ind) ctor
let link_name id = "$_link_" ^ id
let arrow_name id = "$_arrow_" ^ id

let ctor_bit_name ind bit = suffixed (ctor_bit_prefix ^ ind) bit
let case_name ind id = suffixed (case_prefix ^ ind) id
let lam_name id = lam_prefix ^ id
let fix_name id f = "$_fix_" ^ id ^ "_" ^ f
let type_name id = type_prefix ^ id
let member_name id = "$_member_" ^ id
let prop_name id = "$_prop_" ^ id
let cast_name id = "$_cast_" ^ id
let let_name x id = "$_let_" ^ x ^ "_" ^ id

let is_generated_name s = String.starts_with ~prefix:"$_" s

let is_ctor_bit_name s = String.starts_with ~prefix:ctor_bit_prefix s

let drop_def_prefix s = Hhlib.drop_prefix s def_prefix

let defined_lift_symbol axname =
  match
    List.find_opt (Hhlib.string_begins_with axname) [lam_prefix; type_prefix]
  with
  | None -> None
  | Some prefix ->
     let start = String.length prefix in
     let stop =
       try String.index_from axname start '$' with Not_found -> String.length axname
     in
     if stop = start then None else Some (String.sub axname 0 stop)

(* No initial-letter test applies: qualified Rocq names and locals can start
   with a Unicode letter. *)
let is_reserved_name s =
  s = "" || s.[0] = '$' || s = "HAMMER_GOAL"
  || Hhlib.string_begins_with s "_HAMMER_"

let drop_reserved lst = List.filter (fun s -> not (is_reserved_name s)) lst

let remove_duplicates lst = Hhlib.sort_uniq Stdlib.compare lst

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
    if Hhlib.string_begins_with s case_prefix then
      peel (Hhlib.drop_prefix s case_prefix)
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
  List.filter_map
    (fun s ->
       if Hhlib.string_begins_with s prefix then
         subject (Hhlib.drop_prefix s prefix)
       else
         None)
    lst

(* Keep the names carrying [prefix], strip it, and recover the constant behind
   each one with [subject]. *)
let get_prefixed prefix subject lst =
  drop_reserved (prefixed_subjects prefix (fun s -> Some (subject s)) lst)

let get_defs lst =
  remove_duplicates (get_prefixed def_prefix strip_dollar_suffix lst)

let get_typings lst =
  remove_duplicates (get_prefixed typeof_prefix strip_dollar_suffix lst)

let get_cases lst =
  remove_duplicates (get_prefixed case_prefix case_name_subject lst)

type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }

let hinv_name h =
  hinv_prefix ^ String.concat "$" (h.hinv_owner :: h.hinv_ind :: h.hinv_eqs)

let is_hinv_name s = Hhlib.string_begins_with s hinv_prefix

let get_hinvs lst =
  remove_duplicates
    (prefixed_subjects hinv_prefix
       (fun s ->
          (* Hypothesis and inductive names contain no '$'. *)
          match String.split_on_char '$' s with
          | owner :: ind :: eqs ->
             Some { hinv_owner = owner; hinv_ind = ind; hinv_eqs = eqs }
          | _ ->
             None)
       lst)

let get_inversion_premises lst =
  remove_duplicates (get_prefixed inversion_prefix strip_dollar_suffix lst)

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
        @ get_typings lst
        @ get_defs lst
        @ List.concat_map (fun h -> h.hinv_owner :: h.hinv_eqs)
            (get_hinvs lst)))

let get_constructor_code_types lst =
  prefixed_subjects ctor_code_prefix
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
    prefixed_subjects inversion_prefix (fun s -> Some (strip_dollar_suffix s)) lst
    @ prefixed_subjects inj_prefix (fun s -> Some s) lst
    @ prefixed_subjects discrim_prefix first_type lst
    @ prefixed_subjects case_prefix (fun s -> Some (case_name_subject s)) lst
  in
  remove_duplicates
    (drop_reserved
       (get_constructor_code_types lst
        @ List.filter_map head subjects))
