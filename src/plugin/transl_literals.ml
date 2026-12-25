(* What a problem states of its primitive literals: the values of the primitive
   operations, and of the functions defined with them, at these literals, those
   of other functions and the truth of predicates at these values, the types of
   the literals, and that they differ.  A problem may have thousands of literals,
   as those of an array, and a short term may have a long value, so values are
   stated only while there is room in proportion to the size of the problem. *)

open Hammer_lib
open Coqterms
open Evaluation

let literal_type v =
  let env = Global.env () in
  constant_name
    (match Constr.kind v with
     | Constr.Int _ -> Primred.get_int_type env
     | Constr.Float _ -> Primred.get_float_type env
     | _ -> Primred.get_string_type env)

(* The name of the primitive type that [ty] is, also through definitions. *)
let rec primitive_type ty =
  match Constr.kind (fst (Constr.decompose_app_list ty)) with
  | Constr.Const (c, _) ->
     let env = Global.env () in
     if Environ.(is_int63_type env c || is_float64_type env c
                 || is_string_type env c || is_array_type env c)
     then
       Some (constant_name c)
     else
       begin match (Environ.lookup_constant c env).const_body with
       | Declarations.Def ty -> primitive_type ty
       | _ -> None
       end
  | _ -> None

(* What is known of the type of an argument. *)
type argument_type =
  | Primitive of string
  | Sort
  | Argument of int
  (* the argument of this number *)
  | Other

(* The types of the arguments of a term of type [ty], and what it is applied. *)
let argument_types ty =
  let (args, result) = Term.decompose_prod ty in
  let argument_type i ty =
    match Constr.kind ty with
    | Constr.Sort _ -> Sort
    | Constr.Rel n when n <= i -> Argument (i - n)
    | _ -> Option.cata (fun ty -> Primitive ty) Other (primitive_type ty)
  in
  (List.mapi (fun i (_, ty) -> argument_type i ty) (List.rev args), result)

let is_primitive = function Primitive _ -> true | _ -> false

(* What the constant [name] of the translation stands for. *)
type head =
  | Value of Constr.t
  | Type of argument_type list * string option
  (* with its name if it is primitive *)
  | Constructor of Names.constructor * argument_type list
  | Definition of definition
  | Unknown

(* A primitive operation, or a definition of a function or of a predicate. *)
and definition = {
  constant : Names.Constant.t;
  types : argument_type list;
  is_operation : bool;
  (* whether it is a function with an argument or a value of a primitive type *)
}

let head name =
  match Coq_convert.literal_value name with
  | Some v -> Value v
  | None when is_logop name || Atp_names.is_reserved_name name -> Unknown
  | None ->
    match Hhutils.find_global_name name with
    | Some (Names.GlobRef.IndRef ind) ->
       let (_, mip) = Inductive.lookup_mind_specif (Global.env ()) ind in
       Type (fst (argument_types mip.mind_user_arity), None)
    | Some (Names.GlobRef.ConstructRef ((ind, i) as c)) ->
       let (_, mip) = Inductive.lookup_mind_specif (Global.env ()) ind in
       Constructor (c, fst (argument_types mip.mind_user_lc.(i - 1)))
    | Some (Names.GlobRef.ConstRef c) ->
       let cb = Environ.lookup_constant c (Global.env ()) in
       let (types, result) = argument_types cb.const_type in
       let is_predicate = Constr.equal result Constr.mkProp in
       begin match cb.const_body with
       | Declarations.Def _ | Declarations.Primitive _
            when is_predicate || not (Term.isArity cb.const_type) ->
          Definition
            { constant = c; types;
              is_operation =
                not is_predicate
                && (Option.has_some (primitive_type result)
                    || List.exists is_primitive types) }
       | _ when Term.isArity cb.const_type ->
          Type (types, primitive_type (Constr.UnsafeMonomorphic.mkConst c))
       | _ -> Unknown
       end
    | _ -> Unknown

(* The length of the names in a term, with each literal counted [copies]
   times. *)
let rec written_size copies = function
  | Const name ->
     String.length name * (if Atp_names.is_reserved_name name then copies else 1)
  | App(x, y) | Equal(x, y) | Quant(_, (_, x, y)) ->
     written_size copies x + written_size copies y
  | _ -> 0

(* What is known of a term of the translation. *)
type reading = {
  term : coqterm;
  (* the term, with the values of the operations in it *)
  exact : bool Lazy.t;
  (* whether it is the Rocq term, with no argument left out or replaced by the
     translation; the value is right only for such a term *)
  value : value option;
  (* the value, unless the term has none, or is a definition applied to nothing
     computed from a literal *)
  argument : value Lazy.t;
  (* what an application evaluates for the term *)
  is_computed : bool;
  (* whether a literal or a value computed from one is in the term *)
  variables : (string * string option) list option;
  (* the variables at whose values the term has a value, with their types if
     these are primitive; [None] if it depends on something else *)
}

(* A set of variables of an axiom that need values. *)
type pattern = {
  operation : coqterm option;
  (* an operation that has no value because of them; without one, the terms of
     the axiom at their values may be of use for other axioms *)
  needed : Matching.variables;
  types : coqcontext;
  needs_literal : bool;
  (* whether no literal is in it, and none would be the value of a variable *)
}

type axiom = {
  number : int;
  is_local : bool;
  (* whether it is the goal or a hypothesis *)
  mutable occurrences : Matching.occurrence list;
  mutable patterns : pattern list;
  mutable unsorted : string list;
  (* variables that may be types or propositions *)
  computed : coqterm list;
  (* the terms of an instance that were computed from a literal *)
  mutable own_room : int;
  (* the room for the facts of the second and further uses of the axiom *)
}

let new_axiom ?(computed = []) ~is_local number own_room =
  { number; is_local; occurrences = []; patterns = []; unsorted = []; computed;
    own_room }

(* A pattern in the search for the values of its variables. *)
type search = {
  axiom : axiom;
  pattern : pattern;
  places : (Matching.occurrence list * Matching.places) Lazy.t;
  (* the terms of the axiom that have a variable of the pattern *)
  tried : unit Matching.Table.t;
  (* the values at which it was evaluated *)
}

(* Where a term is read: the axiom that it is of, and the variables there that
   are types or propositions. *)
type context = {
  source : axiom;
  sorts : coqcontext;
}

(* The declaration of the variable [name], bound over [body], if its guard says
   that it is a type or a proposition. *)
let sort_variable name = function
  | App(App(Const _, guard), _) ->
     let has_sort (sort, _) = guard = mk_hastype (Var name) (Const sort) in
     List.find_opt has_sort
       [("Set", SortType); ("Type", SortType); ("Prop", SortProp)]
     |> Option.cata (fun (_, sort) -> [(name, sort)]) []
  | _ -> []

let type_variables ctx =
  List.filter_map (fun (x, sort) -> if sort = SortType then Some x else None) ctx

(* The size of [tm] with the values of its variables. *)
let instance_size values =
  let sizes = List.map (fun (x, tm) -> (x, term_size tm)) values in
  let rec size = function
    | Var x -> Option.default 1 (List.assoc_opt x sizes)
    | App(x, y) -> 1 + size x + size y
    | tm -> term_size tm
  in
  size

(* Adds to [axioms] the sets of variables without an operation at whose values a
   term of the axiom may be of use for the operations of others.  The terms that
   can give values to the variables of an operation are of use; [axioms_with]
   gives the axioms with a term with variables that has the same head, the term
   and the variables, and [related] the terms with one of the variables. *)
let add_links related axioms_with axioms =
  let used = Hashtbl.create 64 in
  let rec use_heads axiom needed =
    List.iter
      (fun { Matching.head; _ } ->
         if not (Hashtbl.mem used head) then begin
           Hashtbl.add used head ();
           List.iter link (Hashtbl.find_all axioms_with head)
         end)
      (related needed axiom)
  and link (axiom, { Matching.types; _ }, vars) =
    let needed =
      List.sort_uniq String.compare vars
      |> List.filter
           (fun x -> not (List.mem_assoc x types || List.mem x axiom.unsorted))
      |> List.map (fun x -> (x, None))
    in
    let has_variables pattern =
      List.sort_uniq String.compare (List.map fst pattern.needed)
      = List.map fst needed
    in
    if needed <> [] && not (List.exists has_variables axiom.patterns) then begin
      axiom.patterns <-
        { operation = None; needed; types; needs_literal = true }
        :: axiom.patterns;
      use_heads axiom needed
    end
  in
  List.iter
    (fun axiom ->
       List.iter (fun { needed; _ } -> use_heads axiom needed) axiom.patterns)
    axioms

let add_variable vars (x, ty) =
  match List.assoc_opt x vars with
  | Some (Some _) -> vars
  | Some None when ty = None -> vars
  | _ -> (x, ty) :: List.remove_assoc x vars

(* The state of the search for the facts of a problem. *)

let heads : (string, head) Hashtbl.t = Hashtbl.create 1024
let literals = Hashtbl.create 64
(* the parameters and the bodies of the symbols lifted from [let] *)
let lets = Hashtbl.create 16
let results = Matching.Table.create 64
let patterns = Matching.Table.create 64
let guessed = Matching.Table.create 64
let equations = ref []
let room = ref 0
(* whether a value got no room *)
let full = ref false
(* the literals that occur elsewhere than as a part of an array, last first *)
let used = ref []
let is_used = Hashtbl.create 64

let clear () =
  Evaluation.clear ();
  Hashtbl.reset heads;
  Hashtbl.reset literals;
  Hashtbl.reset lets;
  Matching.Table.reset results;
  Matching.Table.reset patterns;
  Matching.Table.reset guessed;
  equations := [];
  full := false;
  used := [];
  Hashtbl.reset is_used

let add_let_definition (name, ax) =
  let rec add = function
    | Quant(_, (_, _, body)) -> add body
    | Equal(tm, body) ->
       begin match flatten_app tm with
       | Const name, params
            when List.for_all (function Var _ -> true | _ -> false) params ->
          Hashtbl.replace lets name
            (List.concat_map get_free_varnames params, body)
       | _ -> ()
       end
    | _ -> ()
  in
  if Atp_names.(is_let_name (drop_def_prefix name)) then add ax

let head name =
  Hhlib.find_or_add heads name
    (fun () ->
       let head = head name in
       begin match head with
       | Value v -> Hashtbl.add literals (Const name) (literal_type v)
       | _ -> ()
       end;
       head)

let use ctx = function
  | { value = Some (Literal v); term = Const _ as tm; _ } ->
     if not (Hashtbl.mem is_used tm) then begin
       Hashtbl.add is_used tm ();
       used := (tm, literal_type v) :: !used
     end
  | { value = None; variables = Some (_ :: _ as needed); term = App _ as term;
      is_computed; _ } ->
     if not (Matching.Table.mem patterns term) then begin
       Matching.Table.add patterns term ();
       ctx.source.patterns <-
         { operation = Some term; needed; types = ctx.sorts;
           needs_literal =
             not is_computed
             && List.for_all (fun (_, ty) -> ty = None) needed }
         :: ctx.source.patterns
     end
  | _ -> ()

(* A typing says nothing about the value of a variable in it. *)
let occur ctx head args =
  let is_connective =
    match head with
    | Const name -> is_logop name || name = "$HasType"
    | _ -> false
  in
  if args <> [] && not is_connective then begin
    let terms = List.map (fun arg -> arg.term) in
    let all_terms = terms args in
    ctx.source.occurrences <-
      { head; args = all_terms; types = ctx.sorts;
        computed = terms (List.filter (fun arg -> arg.is_computed) args);
        size = lazy (term_size (mk_long_app head all_terms)) }
      :: ctx.source.occurrences
  end

let unknown ?(is_computed = false) exact term =
  { term; exact; value = None; argument = Lazy.from_val (Term term);
    is_computed; variables = None }

let known exact term value is_computed variables =
  { term; exact; value = Some value; argument = Lazy.from_val value;
    is_computed; variables }

let yes = Lazy.from_val true
let no = Lazy.from_val false

let all_variables args =
  List.fold_left
    (fun vars arg ->
       match vars, arg.variables with
       | Some vars, Some vars' -> Some (List.fold_left add_variable vars vars')
       | _ -> None)
    (Some []) args

let has_computed args = List.exists (fun arg -> arg.is_computed) args

(* Whether there is room for something of the size [cost].  All that is built is
   paid for, so that the sizes of all terms together are linear in that of the
   problem, and so is the time to measure them. *)
let pay cost =
  let fits = cost <= !room in
  if fits then room := !room - cost else full := true;
  fits

(* A new literal is written again in its type and in its code. *)
let charge term tm =
  let copies = 2 + Transl_structural.bit_width (Hashtbl.length literals) in
  pay (written_size 1 term + Option.cata (written_size copies) 0 tm)

(* The reading of [tm] and of its subterms.  States the values of the
   operations. *)
let rec visit ctx tm =
  match tm with
  | Const _ | App _ ->
     let (hd, terms) = flatten_app tm in
     let args = List.map (visit ctx) terms in
     begin match hd with
     | Const name when Hashtbl.mem lets name ->
        occur ctx hd args;
        visit_let ctx name args
     | Const name -> visit_app ctx name (head name) args
     | _ ->
        occur ctx hd args;
        List.iter (use ctx) args;
        unknown ~is_computed:(has_computed args) no tm
     end
  | Equal(x, y) ->
     use ctx (visit ctx x);
     use ctx (visit ctx y);
     unknown no tm
  | Quant(_, (name, _, body)) ->
     let ctx = { ctx with sorts = sort_variable name body @ ctx.sorts } in
     use ctx (visit ctx body);
     unknown no tm
  | Var x ->
     (* No value depends on a type. *)
     { (unknown yes tm) with
       variables =
         if List.assoc_opt x ctx.sorts = Some SortType then Some [] else None }
  | _ -> unknown no tm

and visit_app ctx name head args =
  let terms = List.map (fun arg -> arg.term) args in
  let term = mk_long_app (Const name) terms in
  let exact =
    lazy (List.for_all (fun arg -> Lazy.force arg.exact) args
          && Coq_erasure.keeps_arguments ctx.sorts name terms)
  in
  let is_computed =
    has_computed args || List.mem term ctx.source.computed
  in
  (* A constructor says nothing about the value of a variable in it, and the
     value of an operation is stated. *)
  match head with
  | Value v -> known yes term (Literal v) true (Some [])
  | Type (types, _) ->
     occur ctx (Const name) args;
     List.iter (use ctx) args;
     let args = type_arguments ctx types args in
     known exact term (Term term) is_computed (all_variables args)
  | Constructor (c, types) ->
     List.iter (use ctx) args;
     let args = type_arguments ctx types args in
     known exact term (Data (c, List.map (fun arg -> arg.argument) args))
       is_computed (all_variables args)
  | Definition definition when definition.is_operation || is_computed ->
     if not (Lazy.force exact) then
       delay ctx name definition (unknown ~is_computed exact term) args
     else
       begin match Matching.Table.find_opt results term with
       | Some result -> result
       | None -> operate ctx name definition ~is_computed term args
       end
  | Definition definition ->
     let argument =
       lazy (if Lazy.force exact then apply_definition definition args
             else Term term)
     in
     delay ctx name definition { (unknown exact term) with argument } args
  | Unknown ->
     occur ctx (Const name) args;
     List.iter (use ctx) args;
     unknown ~is_computed exact term

(* The lifted [let] with the name [name], which has the value of its body. *)
and visit_let ctx name args =
  let (params, body) = Hashtbl.find lets name in
  let terms = List.map (fun arg -> arg.term) args in
  let term = mk_long_app (Const name) terms in
  let variables = all_variables (type_arguments ctx [] args) in
  let folded =
    { (unknown ~is_computed:(has_computed args) no term) with variables }
  in
  match Matching.Table.find_opt results term with
  | Some result -> result
  | None when variables = Some [] && List.compare_lengths params terms = 0 ->
     let result = visit ctx (simple_substs (List.combine params terms) body) in
     (* The bodies of others in the body may double its size each time. *)
     let result = if pay (term_size result.term) then result else folded in
     Matching.Table.add results term result;
     result
  | None -> folded

and apply_definition definition args =
  List.fold_left (fun f arg -> apply f arg.argument)
    (constant definition.constant) args

(* The value of a definition, or the truth of a predicate. *)
and evaluate definition args =
  match apply_definition definition args with
  | Family _ | Product _ as v -> `Holds (holds v)
  | v -> `Value (v, try Some (to_term v) with No_value -> None)

and operate ctx name definition ~is_computed term args =
  let variables = all_variables (type_arguments ctx definition.types args) in
  let state fact =
    let vars = List.map (fun x -> (x, type_any)) (get_free_varnames fact) in
    equations := mk_long_forall vars fact :: !equations
  in
  match bounded (fun () -> evaluate definition args) with
  | `Holds holds ->
     occur ctx (Const name) args;
     List.iter (use ctx) args;
     let result = known yes term (Term term) true variables in
     if charge term None then begin
       state (if holds then term else mk_not term);
       Matching.Table.add results term result
     end;
     result
  | `Value ((Elements _ as v), _) -> known yes term v true variables
  | `Value (v, tm) ->
     List.iter (use ctx) args;
     let fits = charge term tm in
     begin match Option.map (visit ctx) (if fits then tm else None) with
     | Some ({ exact = lazy true; term = tm; _ } as result) ->
        let result = { result with is_computed = true } in
        state (mk_eq term tm);
        Matching.Table.add results term result;
        result
     | _ -> known yes term v true variables
     end
  | exception No_value ->
     let result =
       delay ctx name definition (unknown ~is_computed yes term) args
     in
     if result.variables = Some [] then { result with variables = None }
     else result

(* The reading [reading] of a definition that is not evaluated, but may have a
   value where its variables have one or as an argument. *)
and delay ctx name definition reading args =
  if not definition.is_operation then occur ctx (Const name) args;
  let args = type_arguments ctx definition.types args in
  let variables = all_variables args in
  List.iter (use ctx) args;
  { reading with variables }

(* A variable gets the type of the argument in whose place it is.  One that
   may be a proposition gets no value: where the translation left out proofs of
   it, nothing is left out at a type. *)
and type_arguments ctx types args =
  let primitive_type = function
    | Primitive ty -> Some ty
    | Argument n ->
       begin match (List.nth args n).term with
       | Const name -> (match head name with Type (_, ty) -> ty | _ -> None)
       | _ -> None
       end
    | Sort | Other -> None
  in
  List.mapi
    (fun i arg ->
       match arg with
       | { term = Var x; _ } ->
          let ty = List.nth_opt types i in
          if List.mem_assoc x ctx.sorts then
            arg
          else if ty = Some Sort then begin
            ctx.source.unsorted <- x :: ctx.source.unsorted;
            arg
          end else
            { arg with variables = Some [(x, Option.bind ty primitive_type)] }
       | _ -> arg)
    args

let is_operation name =
  match head name with
  | Definition { is_operation; _ } -> is_operation
  | _ -> false

(* Reads the axioms, the local ones first, each with twice its size as room,
   since an equation repeats an operation of the problem before it gives the
   value.  Matches give values to the variables by their names, so no two of
   them have the same. *)
let read_axioms ~local global =
  let axioms =
    List.map (fun (_, ax) -> (true, refresh_bvars ax)) local
    @ List.map (fun (_, ax) -> (false, refresh_bvars ax)) global
    |> List.mapi
         (fun i (is_local, ax) ->
            (ax, new_axiom ~is_local i (2 * written_size 1 ax)))
  in
  room := List.fold_left (fun n (_, axiom) -> n + axiom.own_room) 0 axioms;
  List.map
    (fun (formula, axiom) ->
       let ctx = { source = axiom; sorts = [] } in
       use ctx (visit ctx formula);
       axiom)
    axioms

(* The problem of the axioms, and the searches of each with their numbers and by
   the heads of the terms with variables. *)
let searches axioms =
  let problem =
    Matching.create
      ~targets:
        (List.concat_map (fun axiom -> List.rev axiom.occurrences) axioms)
      ~literals:(List.rev !used)
      ~literal_type:(Hashtbl.find_opt literals) ~is_operation
      ~is_definition:
        (fun name -> match head name with Definition _ -> true | _ -> false)
      ~is_value:
        (fun name ->
           match head name with Value _ | Constructor _ -> true | _ -> false)
  in
  (* the terms with variables of each axiom, with these variables *)
  let open_terms =
    let rec add_variables vars = function
      | Var x -> x :: vars
      | App(x, y) -> add_variables (add_variables vars x) y
      | Const _ -> vars
      | tm -> get_free_varnames tm @ vars
    in
    let open_term ({ Matching.args; _ } as term) =
      match List.fold_left add_variables [] args with
      | [] -> None
      | vars -> Some (term, vars)
    in
    List.map (fun axiom -> List.filter_map open_term axiom.occurrences) axioms
    |> Array.of_list
  in
  let related needed axiom =
    List.filter
      (fun (_, vars) -> List.exists (fun (x, _) -> List.mem x vars) needed)
      open_terms.(axiom.number)
    |> List.map fst
  in
  let axioms_with = Hashtbl.create 1024 in
  List.iter
    (fun axiom ->
       List.iter
         (fun (term, vars) ->
            Hashtbl.add axioms_with term.Matching.head (axiom, term, vars))
         open_terms.(axiom.number))
    axioms;
  add_links related axioms_with axioms;
  let search axiom ({ needed; types; needs_literal; _ } as pattern) =
    let places =
      lazy
        (let terms = related needed axiom in
         (terms,
          Matching.places problem ~types:(type_variables types) ~needs_literal
            needed terms))
    in
    { axiom; pattern; places; tried = Matching.Table.create 8 }
  in
  let searches =
    List.map (fun axiom -> List.rev_map (search axiom) axiom.patterns) axioms
    |> Array.of_list
  in
  let searches_with head =
    List.map (fun (axiom, _, _) -> axiom.number)
      (Hashtbl.find_all axioms_with head)
  in
  (problem, searches, searches_with)

(* Evaluates the pattern at a solution, and then [terms] of the axiom, if there
   is room.  Returns the terms there. *)
let instantiate terms { axiom; pattern; _ } { Matching.values; computed } =
  let instance =
    new_axiom ~computed ~is_local:axiom.is_local axiom.number 0
  in
  let terms =
    Option.List.cons pattern.operation
      (List.map (fun { Matching.head; args; _ } -> mk_long_app head args) terms)
  in
  let instance_size = instance_size values in
  let ctx = { source = instance; sorts = pattern.types } in
  if pay (List.fold_left (fun n tm -> n + instance_size tm) 0 terms) then
    List.iter
      (fun tm -> ignore (visit ctx (simple_substs values tm)))
      terms;
  instance.occurrences

let use_axiom search solution =
  instantiate (fst (Lazy.force search.places)) search solution

(* The same for a further use of the axiom, in its own room: a lemma such as
   [P x -> P (add x 1)] has a use at each term that it gives, and would leave no
   room to the others. *)
let use_again ({ axiom; _ } as search) solution =
  let given = min axiom.own_room !room in
  let rest = !room - given in
  room := given;
  let terms = use_axiom search solution in
  axiom.own_room <- axiom.own_room - given + !room;
  room := !room + rest;
  terms

(* Whether a variable may be guessed.  The same operation of one variable has
   the same instances at the literals in every axiom, and is guessed once.  The
   lemmas have many definitions that are not operations.  These would take the
   steps and the room, and are guessed only in the goal and the hypotheses. *)
let can_guess { axiom; pattern; _ } =
  match pattern with
  | { operation = Some operation; needed; needs_literal = false; _ } ->
     let is_operation =
       match flatten_app operation with
       | Const name, _ -> is_operation name
       | _ -> false
     in
     (is_operation || axiom.is_local) &&
       begin match needed with
       | [(x, _)] ->
          let key = simple_substs [(x, Var "")] operation in
          not (Matching.Table.mem guessed key)
          && (Matching.Table.add guessed key (); true)
       | _ -> true
       end
  | _ -> false

(* Tries one match or takes one instance of each search in turn, until there is
   no room for the next instance, so that no axiom takes all the room.  Returns
   the terms of the instances. *)
let run problem ~steps ?(guess = false) ?(use_recent = false) use searches =
  let terms = ref [] in
  let queue = Queue.create () in
  List.iter
    (fun search ->
       let places = snd (Lazy.force search.places) in
       Queue.add
         (search, Matching.solutions problem places ~steps ~guess ~use_recent)
         queue)
    searches;
  while not (Queue.is_empty queue) do
    let (({ tried; _ } as search), solutions) = Queue.pop queue in
    match solutions () with
    | Seq.Nil -> ()
    | Seq.Cons (None, solutions) -> Queue.add (search, solutions) queue
    | Seq.Cons (Some solution, solutions) ->
       full := false;
       let values =
         List.sort compare solution.Matching.values
         |> List.concat_map (fun (x, tm) -> [Var x; tm])
       in
       let key = mk_long_app (Const "") values in
       if not (Matching.Table.mem tried key) then begin
         Matching.Table.add tried key ();
         terms := use search solution @ !terms
       end;
       if not !full then Queue.add (search, solutions) queue
  done;
  !terms

(* The types of the literals, and that those of one type differ. *)
let literal_facts () =
  let typed =
    Hashtbl.fold (fun tm ty typed -> (ty, tm) :: typed) literals []
    |> List.sort compare
  in
  let distinct ty =
    let terms = List.filter (fun (ty', _) -> ty' = ty) typed in
    Transl_structural.add_discrimination ty (List.length terms)
      (List.mapi (fun i (_, tm) -> (i, string_of_int i, [], tm)) terms)
    |> Transl_state.extract_axioms |> List.map snd
  in
  List.map (fun (ty, tm) -> mk_hastype tm (Const(ty))) typed
  @ List.concat_map distinct (List.sort_uniq String.compare (List.map fst typed))

(* The facts about the literals in the goal and the hypotheses, which are the
   first to get room, and in the other axioms.  A prover can use
   [forall x y, ltb x y = true -> R x y] for [R 2 3] only if it has the value of
   [ltb 2 3], a term that is not in the problem.  Therefore the operations of an
   axiom are evaluated also at the values of its variables at which it is of
   use, see [Matching].
   The value of an operation is often an argument of a function that is not one,
   as in [Z.lt (to_Z x) (to_Z y)].  So any definition is evaluated at what was
   computed from a literal.  A problem may as well have [Z.lt 2 3] itself, but
   no literal is there, and the lemmas on [Z.lt] are for that. *)
let facts ~local global =
  clear ();
  Evaluation.reset ();
  List.iter add_let_definition (local @ global);
  let axioms = read_axioms ~local global in
  let size = List.fold_left (fun n axiom -> n + axiom.own_room) 0 axioms in
  let (problem, searches, searches_with) = searches axioms in
  let all_searches = List.concat (Array.to_list searches) in
  (* the steps for matching, in proportion to the size as well *)
  let steps = ref size in
  let use_recent use can_use =
    List.concat_map searches_with (Matching.recent_heads problem)
    |> List.sort_uniq Int.compare
    |> List.concat_map (Array.get searches)
    |> List.filter can_use
    |> run problem ~steps ~use_recent:true use
  in
  (* Uses the axioms where they match the new terms that this gives. *)
  let rec use_again_at terms =
    if Matching.add_targets problem terms then
      use_again_at (use_recent use_again (fun _ -> true))
  in
  let needs_literal { pattern; _ } = pattern.needs_literal in
  let others = List.filter (fun search -> not (needs_literal search)) in
  let terms = run problem ~steps use_axiom (others all_searches) in
  (* These patterns can use only terms with a literal, and most have none. *)
  let terms' = use_recent use_axiom needs_literal in
  use_again_at (terms' @ terms);
  (* A guess is of less use than a match.  Its terms are not followed. *)
  ignore
    (run problem ~steps:(ref size) ~guess:true (instantiate [])
       (List.filter can_guess all_searches));
  List.rev !equations @ literal_facts ()
  |> List.mapi
       (fun i fact -> mk_axiom ("_HAMMER_COQ_LITERAL_" ^ string_of_int i) fact)
