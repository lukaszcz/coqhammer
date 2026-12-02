type hhterm =
   Id of string (* may be a constant or variable *)
 | Comb of hhterm * hhterm

type hhterm_thunk = {
  ht_make : unit -> hhterm;
  mutable ht_value : hhterm option;
}

(* What the kernel records of a declaration besides its type and value. *)
type kernel_facts =
  | Inductive_facts of { if_block : string list; if_finite : bool }
  (* an inductive: the inductives of its mutual block, itself included, in
     the order of the block, and whether the block is inductive, not
     coinductive *)
  | Constructor_facts of bool
  (* a constructor: whether it has a field whose type depends on an earlier
     field; its inductive is in its name term ([constructor_inductive]) *)
  | No_facts
  (* any other declaration *)

type hhdef =
  hhterm (* "name" term; use get_hhdef_name to extract the name string *) *
    bool (* is opaque? *) *
    hhterm (* kind; Comb(Id "$Sort", Id "$Prop") if type is a proposition *) *
    hhterm_thunk (* type *) *
    hhterm_thunk (* term: definiens (value or proof term) *) *
    kernel_facts Lazy.t (* read from the kernel on demand *)

let delay_hhterm make = { ht_make = make; ht_value = None }

let force_hhterm thunk =
  match thunk.ht_value with
  | Some value -> value
  | None ->
     let value = thunk.ht_make () in
     thunk.ht_value <- Some value;
     value

let release_hhdef ((_, _, _, ty, term, _) : hhdef) =
  ty.ht_value <- None;
  term.ht_value <- None

(* The value of [thunk], computed when it is not cached and then not cached
   either: a read that leaves [thunk] as it was. *)
let peek_hhterm thunk =
  match thunk.ht_value with
  | Some value -> value
  | None -> thunk.ht_make ()

let get_hhterm_name (c : hhterm) : string =
  match c with
  | Comb(Comb(Id "$Construct", _), Id constrname) ->
    constrname
  | Comb(Id "$Const", Id name) ->
    name
  | Comb(Comb(Id "$Ind", Id indname), _) ->
    indname
  | Comb(Id "$Var", Id name) ->
    name
  | _ ->
    ""

let get_hhdef_name ((c, _, _, _, _, _) : hhdef) : string =
  get_hhterm_name c

let hhdef_kernel_facts ((_, _, _, _, _, facts) : hhdef) = facts

let rec hhterm_size (t : hhterm) : int =
  match t with
  | Id _ -> 1
  | Comb (x, y) -> 1 + hhterm_size x + hhterm_size y

(* A variable (a section variable or a local hypothesis) is not a
   global object: its name may denote something else in another
   context. *)
let hhdef_is_var ((c, _, _, _, _, _) : hhdef) : bool =
  match c with
  | Comb(Id "$Var", Id _) -> true
  | _ -> false

(* The inductive a constructor belongs to, and an inductive's own name.  Both
   read the same [$Construct]/[$Ind] encoding as [get_hhterm_name], so they
   belong beside it rather than in the modules that group definitions by their
   inductive. *)
let constructor_inductive ((c, _, _, _, _, _) : hhdef) : string option =
  match c with
  | Comb(Comb(Id "$Construct", Comb(Comb(Id "$Ind", Id ind), _)), Id _) ->
     Some ind
  | _ -> None

let inductive_name ((c, _, _, _, _, _) : hhdef) : string option =
  match c with
  | Comb(Comb(Id "$Ind", Id ind), _) -> Some ind
  | _ -> None

let rec string_of_hhterm t =
  match t with
  | Id(s) -> s
  | Comb(x, y) -> string_of_hhterm x ^ " @ (" ^ string_of_hhterm y ^ ")"
