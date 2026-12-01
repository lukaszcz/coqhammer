(* Definitions hash *)

open Coqterms

(* Each entry is kept with the declaration of the kernel it is converted
   from, if any, so that the facts of a declaration exist exactly when its
   entry does. *)
let defhash = Hashtbl.create 1024

let add_entry name x source =
  if Hashtbl.mem defhash name then
    failwith ("duplicate global definition of " ^ name);
  Hashtbl.add defhash name (ref x, source)

let add_lazy ~source name x = add_entry name x (Some source)

let add x = add_entry (coqdef_name x) (lazy x) None

let remove name =
  Hashtbl.remove defhash name

let clear () = Hashtbl.clear defhash

(* An entry is converted on its first lookup, which may be made inside a
   scope of [with_unique_ids_returned], and the converted declaration is kept
   with the fresh identifiers its conversion consumed. *)
let find name =
  try
    let entry = !(fst (Hashtbl.find defhash name)) in
    keeping_unique_ids (fun () -> Lazy.force entry)
  with Not_found ->
    failwith ("Defhash.find: " ^ name)

let mem name = Hashtbl.mem defhash name

let source name = Option.bind (Hashtbl.find_opt defhash name) snd

let kernel_facts name =
  Option.map
    (function
      | (_, Some source) -> Lazy.force (Hh_term.hhdef_kernel_facts source)
      | (_, None) -> Hh_term.No_facts)
    (Hashtbl.find_opt defhash name)
