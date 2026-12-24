module StringSet = Set.Make(String)

let comp f g x = f (g x)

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

let string_begins_with s1 s2 =
  try
    String.sub s1 0 (String.length s2) = s2
  with Invalid_argument _ ->
    false

let drop_prefix s pref =
  if string_begins_with s pref then
    let plen = String.length pref in
    String.sub s plen (String.length s - plen)
  else
    s

(* [f ()] with [r] set to [v], and set back when [f] returns or raises. *)
let with_ref r v f =
  let previous = !r in
  r := v;
  Fun.protect ~finally:(fun () -> r := previous) f

(* [f ()], with [cleanup ()] run when [f] returns or raises.  Unlike with
   [Fun.protect], an exception of [cleanup] propagates as itself rather than
   as [Fun.Finally_raised]: a signal arriving meanwhile raises [Sys.Break] or
   [Control.Timeout], which must stay recognizable as an interrupt. *)
let protect cleanup f =
  match f () with
  | r -> cleanup (); r
  | exception e ->
     let backtrace = Printexc.get_raw_backtrace () in
     cleanup ();
     Printexc.raise_with_backtrace e backtrace

(* [f ()] with SIGINT and SIGALRM blocked in the calling thread, so
   that neither Ctrl-C ([Sys.Break]) nor an enclosing [Timeout] can
   interrupt it; a signal arriving meanwhile is delivered when [f]
   returns. *)
let with_signals_blocked f =
  let old = Thread.sigmask Unix.SIG_BLOCK [Sys.sigint; Sys.sigalrm] in
  protect (fun () -> ignore (Thread.sigmask Unix.SIG_SETMASK old)) f

(* The bindings of the string-keyed [tbl], in the byte order of their keys:
   unlike the order of [Hashtbl.iter], it does not depend on the size the
   bucket array has reached. *)
let sorted_bindings tbl =
  List.sort (fun (k1, _) (k2, _) -> String.compare k1 k2)
    (Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl [])

let rec oiter out f sep = function
    [] -> ()
  | [e] -> f e
  | h :: t -> f h; out sep; oiter out f sep t

let rec sfold f sep = function
    [] -> ""
  | [e] -> f e
  | h :: t -> f h ^ sep ^ sfold f sep t

(* The value of [key] in [table], which is [make ()] added there if it has
   none. *)
let find_or_add table key make =
  match Hashtbl.find_opt table key with
  | Some value -> value
  | None ->
     let value = make () in
     Hashtbl.add table key value;
     value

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
