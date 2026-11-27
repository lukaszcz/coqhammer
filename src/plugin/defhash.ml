(* Definitions hash *)

open Coqterms

let defhash = Hashtbl.create 1024

let add_lazy name x =
  if Hashtbl.mem defhash name then
    failwith ("duplicate global definition of " ^ name);
  Hashtbl.add defhash name (ref x)

let add x =
  add_lazy (coqdef_name x) (lazy x)

let remove name =
  Hashtbl.remove defhash name

let clear () = Hashtbl.clear defhash

(* An entry is converted on its first lookup, which may be made inside a
   scope of [with_unique_ids_returned], and the converted declaration is kept
   with the fresh identifiers its conversion consumed. *)
let find name =
  try
    let entry = !(Hashtbl.find defhash name) in
    keeping_unique_ids (fun () -> Lazy.force entry)
  with Not_found ->
    failwith ("Defhash.find: " ^ name)

let mem name = Hashtbl.mem defhash name
