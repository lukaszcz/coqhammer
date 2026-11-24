module StringSet = Set.Make(String)

let comp f g x = f (g x)

let flip f x y = f y x

let strset_from_lst lst = List.fold_left (fun a x -> StringSet.add x a) StringSet.empty lst

let mk_pairs lst =
  let rec hlp lst acc =
    match lst with
    | h :: t -> hlp t (List.fold_left (fun a x -> (h, x) :: a) acc t)
    | [] -> acc
  in
  hlp lst []

let mk_all_pairs lst1 lst2 =
  List.fold_left (fun a x -> List.fold_left (fun a y -> (x, y) :: a) a lst2) [] lst1

(* numbers from m up to but not including n *)
let range m n =
  let rec go acc i j =
    if i >= j then acc else go (i :: acc) (i+1) j
  in List.rev (go [] m n)

let rec zip xs ys =
  match xs with
  | []    -> []
  | x::vs -> match ys with
             | []    -> []
             | y::ws -> (x,y)::(zip vs ws)

let unique cmp lst =
  let rec pom prev lst =
    match lst with
    | [] -> []
    | h :: t ->
      if cmp prev h = 0 then
        pom prev t
      else
        h :: pom h t
  in
  match lst with
  | [] -> []
  | h :: t -> h :: pom h t

let sort_uniq cmp lst =
  unique cmp (List.sort cmp lst)

let rec take n lst =
  if n = 0 then
    []
  else
    match lst with
    | [] -> []
    | h :: t -> h :: take (n - 1) t

let rec drop n lst =
  if n = 0 then
    lst
  else
    match lst with
    | [] -> []
    | h :: t -> drop (n - 1) t

let rec rev_combine lst1 lst2 acc =
  match lst1, lst2 with
  | h1 :: t1, h2 :: t2 ->
      rev_combine t1 t2 ((h1, h2) :: acc)
  | [], [] ->
      acc
  | _ ->
      raise (Invalid_argument "rev_combine")

let index x =
  let rec ind n l =
    match l with
      [] -> failwith "index"
    | (h::t) -> if Stdlib.compare x h = 0 then n else ind (n + 1) t in
  ind 0;;

let assoc_index x =
  let rec ind n l =
    match l with
      [] -> failwith "assoc_index"
    | ((y,_)::t) -> if Stdlib.compare x y = 0 then n else ind (n + 1) t
  in
  ind 0;;

let massoc x lst =
  try
    Some (List.assoc x lst)
  with Not_found ->
    None

let string_contains s1 s2 =
  let re = Str.regexp_string s2
  in
  try ignore (Str.search_forward re s1 0); true
  with Not_found -> false

let string_begins_with s1 s2 =
  try
    String.sub s1 0 (String.length s2) = s2
  with _ ->
    false

let drop_prefix s pref =
  if string_begins_with s pref then
    let plen = String.length pref in
    String.sub s plen (String.length s - plen)
  else
    s

(* The words of [s], in order: its maximal nonempty substrings with no
   character [is_blank] accepts. *)
let words is_blank s =
  let rec go acc start i =
    let with_word () = if i > start then String.sub s start (i - start) :: acc else acc in
    if i = String.length s then
      List.rev (with_word ())
    else if is_blank s.[i] then
      go (with_word ()) (i + 1) (i + 1)
    else
      go acc start (i + 1)
  in
  go [] 0 0

let rec oiter out f sep = function
    [] -> ()
  | [e] -> f e
  | h :: t -> f h; out sep; oiter out f sep t

let rec sfold f sep = function
    [] -> ""
  | [e] -> f e
  | h :: t -> f h ^ sep ^ sfold f sep t

module type Memo =
  sig
    type key
    val memoize : (key -> 'a) -> key -> 'a
  end

module MakeMemo (H : Hashtbl.HashedType) : Memo with type key = H.t =
  struct
    module Htbl = Hashtbl.Make(H)

    type key = H.t

    let memoize (f : key -> 'a) =
      let cache = Htbl.create 128 in
      begin fun x ->
        try
          Htbl.find cache x
        with Not_found ->
          begin
            let y = f x in
            Htbl.add cache x y;
            y
          end
      end
  end
