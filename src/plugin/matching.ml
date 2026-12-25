open Coqterms

type occurrence = {
  head : coqterm;
  args : coqterm list;
  types : coqcontext;
  computed : coqterm list;
  size : int Lazy.t;
}

(* The hash of the standard library looks only at the beginning of a term, which
   many terms may share. *)
module Table = Hashtbl.Make (struct
  type t = coqterm
  let equal = (=)
  let rec hash = function
    | App(x, y) -> 31 * hash x + hash y
    | tm -> Hashtbl.hash tm
end)

type variables = (string * string option) list
type values = (string * coqterm) list
type solution = { values : values; computed : coqterm list }

(* A variable with its type and the terms that can give it a value. *)
type place = string * string option * occurrence list

type places = {
  types : string list;
  needs_literal : bool;
  terms : place list;
}

(* The terms to match with that have one head, and those of them with a computed
   argument, with their numbers. *)
type targets = {
  all : int * occurrence list;
  with_computed : int * occurrence list;
}

type problem = {
  literals : (coqterm * string) list;
  literal_type : coqterm -> string option;
  is_operation : string -> bool;
  is_definition : string -> bool;
  is_value : string -> bool;
  waiting : (coqterm, occurrence) Hashtbl.t;
  (* the initial terms by their heads *)
  targets : (coqterm, targets) Hashtbl.t;
  (* the terms by their heads, for the heads that were needed *)
  mutable recent : (coqterm, targets) Hashtbl.t;
  (* those added last *)
  known : unit Table.t;
}

let is_computed ({ computed; _ } : occurrence) = computed <> []

let no_targets = { all = (0, []); with_computed = (0, []) }

let add_target term { all; with_computed } =
  let add (n, terms) = (n + 1, term :: terms) in
  { all = add all;
    with_computed =
      if is_computed term then add with_computed else with_computed }

(* The terms by their heads, the last one of [terms] first. *)
let index terms =
  let table = Hashtbl.create 64 in
  List.iter
    (fun ({ head; _ } as term) ->
       let targets = Option.default no_targets (Hashtbl.find_opt table head) in
       Hashtbl.replace table head (add_target term targets))
    terms;
  table

let rec is_closed = function
  | Const _ -> true
  | App(x, y) -> is_closed x && is_closed y
  | _ -> false

let is_seed term = is_computed term && List.for_all is_closed term.args

let create ~targets ~literals ~literal_type ~is_operation ~is_definition
      ~is_value =
  let waiting = Hashtbl.create 1024 in
  List.iter (fun term -> Hashtbl.add waiting term.head term) targets;
  { literals; literal_type; is_operation; is_definition; is_value; waiting;
    targets = Hashtbl.create 64;
    recent = index (List.rev (List.filter is_seed targets)); known = Table.create 64 }

(* Whether a match with [tm] may give a value to a variable. *)
let rec has_closed_part tm =
  is_closed tm || List.exists has_closed_part (snd (flatten_app tm))

let add problem ({ head; args; _ } as term : occurrence) =
  let targets = Hashtbl.find problem.targets head in
  let key = mk_long_app head args in
  List.exists has_closed_part args
  && not (Table.mem problem.known key)
  && begin
      Table.add problem.known key ();
      Hashtbl.replace problem.targets head (add_target term targets);
      true
    end

let targets problem head =
  if not (Hashtbl.mem problem.targets head) then begin
    Hashtbl.add problem.targets head no_targets;
    List.iter (fun term -> ignore (add problem term))
      (Hashtbl.find_all problem.waiting head)
  end;
  Hashtbl.find problem.targets head

let add_targets problem terms =
  let add term =
    ignore (targets problem term.head);
    add problem term
  in
  let terms = List.filter add terms in
  problem.recent <- index terms;
  terms <> []

let places problem ~types ~needs_literal variables occurrences =
  let rec gives_value x tm =
    match flatten_app tm with
    | Var y, [] -> x = y
    | Const name, _ when problem.is_operation name -> false
    | _, args -> List.exists (gives_value x) args
  in
  let place (x, ty) =
    (x, ty,
     List.filter (fun { args; _ } -> List.exists (gives_value x) args)
       occurrences)
  in
  { types; needs_literal; terms = List.map place variables }

let recent_heads problem =
  Hashtbl.fold (fun head _ heads -> head :: heads) problem.recent []

let rec is_part tm tm' =
  tm = tm' ||
    match tm' with
    | App(x, y) -> is_part tm x || is_part tm y
    | _ -> false

(* The solution [solution] with the values with which [occurrence] is the term
   [target].  A variable that needs none, or would get one that is of no use,
   stays without.  A value may have another type than the variable where the
   translation left out arguments.  The operation is then not exact, and is not
   evaluated. *)
let match_occurrence problem places solution occurrence target =
  let is_seed = lazy (is_seed target) in
  let bind ({ values; computed } as solution) x tm =
    let fits =
      List.exists
        (function
          | (y, Some ty, _) -> x = y && problem.literal_type tm = Some ty
          | (y, None, _) -> x = y && is_closed tm)
        places.terms
      || (List.mem x places.types && is_closed tm)
    in
    match List.assoc_opt x values with
    | _ when not fits -> Some solution
    | None ->
       Some
         { values = (x, tm) :: values;
           computed =
             if Lazy.force is_seed && List.exists (is_part tm) target.computed
             then tm :: computed
             else computed }
    | Some tm' -> if tm = tm' then Some solution else None
  in
  let rec match_term solution open_tm tm =
    match flatten_app open_tm, flatten_app tm with
    | (Var x, []), _ -> bind solution x tm
    | (Const name, _), _ when problem.is_operation name -> Some solution
    | (hd, args), (hd', args') when hd = hd' -> match_terms solution args args'
    | (Const name, _), (Const name', _)
         when problem.is_definition name && problem.is_value name' ->
       Some solution
    | _ -> None
  and match_terms solution open_tms tms =
    match open_tms, tms with
    | [], [] -> Some solution
    | open_tm :: open_tms, tm :: tms ->
       Option.bind (match_term solution open_tm tm)
         (fun solution -> match_terms solution open_tms tms)
    | _ -> None
  in
  match_terms solution occurrence.args target.args

let solutions problem places ~steps ~guess ~use_recent =
  let spend n = steps := !steps - n; !steps >= 0 in
  (* A variable of a primitive type gets a literal. *)
  let targets_for ~use_recent ty { head; _ } =
    let { all; with_computed } =
      if use_recent then
        Option.default no_targets (Hashtbl.find_opt problem.recent head)
      else
        targets problem head
    in
    if ty = None then all else with_computed
  in
  (* With [use_recent], the first variable gets its value from a recent term. *)
  let rec solve ~use_recent guess solution = function
    | [] -> if guess then Seq.empty else Seq.return (Some solution)
    | (x, _, _) :: rest when List.mem_assoc x solution.values ->
       solve ~use_recent guess solution rest
    | (x, ty, occurrences) :: rest ->
       let is_solved { values; computed } =
         List.mem_assoc x values && (computed <> [] || not places.needs_literal)
       in
       let matched () =
         List.to_seq occurrences
         |> Seq.flat_map
              (fun occurrence ->
                 List.to_seq (snd (targets_for ~use_recent ty occurrence))
                 |> Seq.take_while
                      (fun { size; _ } -> spend (Lazy.force size))
                 |> Seq.flat_map
                      (fun target ->
                         match
                           match_occurrence problem places solution occurrence
                             target
                         with
                         | Some solution when is_solved solution ->
                            solve ~use_recent:false guess solution rest
                         | _ -> Seq.return None))
       in
       let guessed () =
         List.to_seq problem.literals
         |> Seq.take_while (fun _ -> spend 1)
         |> Seq.filter (fun (_, ty') -> ty = Some ty')
         |> Seq.flat_map
              (fun (tm, _) ->
                 let values = (x, tm) :: solution.values in
                 solve ~use_recent:false false { solution with values }
                   rest)
       in
       Seq.append
         (if guess && rest = [] then Seq.empty else matched ())
         (if guess then guessed () else Seq.empty)
  in
  (* the variables with the fewest terms first, so that a failure is early *)
  let counted =
    List.map
      (fun ((_, ty, occurrences) as place) ->
         let add n tm = n + fst (targets_for ~use_recent:false ty tm) in
         (List.fold_left add 0 occurrences, place))
      places.terms
    |> List.sort (fun (n, _) (m, _) -> Int.compare n m)
  in
  let unmatched = List.filter (fun (n, _) -> n = 0) counted in
  let terms = List.map snd counted in
  let start = { values = []; computed = [] } in
  if List.compare_length_with unmatched (Bool.to_int guess) > 0 then
    Seq.empty
  else if use_recent then
    (* each variable in turn as the first *)
    Seq.flat_map
      (fun ((x, _, _) as place) ->
         solve ~use_recent guess start
           (place :: List.filter (fun (y, _, _) -> x <> y) terms))
      (List.to_seq terms)
  else
    solve ~use_recent guess start terms
