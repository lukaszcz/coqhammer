(* What a problem states of its primitive literals: the values of the primitive
   operations, and of the functions defined with them, at these literals, their
   types, and that they differ.  A problem may have thousands of literals, as
   those of an array, and a short term may have a long value, so values are
   stated only while there is room in proportion to the size of the problem. *)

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

(* What the constant [name] of the translation stands for. *)
type head =
  | Value of Constr.t
  | Type
  | Constructor of Names.constructor
  | Operation of Names.Constant.t * string option list
  (* a primitive operation, or a definition with an argument or a value of a
     primitive type; with the primitive types of the arguments *)
  | Unknown

let head name =
  match Coq_convert.literal_value name with
  | Some v -> Value v
  | None when is_logop name || Atp_names.is_reserved_name name -> Unknown
  | None ->
    match Nametab.global_of_path (Libnames.path_of_string name) with
    | Names.GlobRef.IndRef _ -> Type
    | Names.GlobRef.ConstructRef c -> Constructor c
    | Names.GlobRef.ConstRef c ->
       let cb = Environ.lookup_constant c (Global.env ()) in
       if Term.isArity cb.const_type then
         Type
       else
         begin match cb.const_body with
         | Declarations.Def _ | Declarations.Primitive _ ->
            let (args, result) = Term.decompose_prod cb.const_type in
            let types = List.rev_map (fun (_, ty) -> primitive_type ty) args in
            if List.exists Option.has_some (primitive_type result :: types) then
              Operation (c, types)
            else
              Unknown
         | _ -> Unknown
         end
    | _ -> Unknown
    | exception Not_found -> Unknown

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
  variables : (string * string) list option;
  (* the variables, with their types, at whose values the term has a value;
     [None] if it depends on something else *)
}

(* The declaration of the variable [name], bound over [body], if its guard says
   that it is a type. *)
let type_variable name = function
  | App(App(Const _, guard), _)
       when List.exists (fun sort -> guard = mk_hastype (Var name) (Const sort))
              ["Set"; "Type"] ->
     [(name, SortType)]
  | _ -> []

(* A table with its keys in the order in which they were added, last first. *)
let add_new (table, keys) key v =
  if not (Hashtbl.mem table key) then begin
    Hashtbl.add table key v;
    keys := (key, v) :: !keys
  end

(* The facts about the literals in [axioms].  The first of them are the first to
   get room. *)
let facts axioms =
  Evaluation.reset ();
  (* Twice the size, since an equation repeats an operation of the problem before
     it gives the value. *)
  let room =
    ref (2 * List.fold_left (fun n (_, ax) -> n + written_size 1 ax) 0 axioms)
  in
  let heads = Hashtbl.create 1024 in
  let literals = Hashtbl.create 64 in
  let head name =
    match Hashtbl.find_opt heads name with
    | Some head -> head
    | None ->
       let head = head name in
       Hashtbl.add heads name head;
       begin match head with
       | Value v -> Hashtbl.add literals (Const name) v
       | _ -> ()
       end;
       head
  in
  let results = Hashtbl.create 64 in
  let equations = ref [] in
  (* whether a value got no room *)
  let full = ref false in
  (* the literals that occur elsewhere than as a part of an array *)
  let used = (Hashtbl.create 64, ref []) in
  (* the operations on a variable that are not a part of another one *)
  let patterns = (Hashtbl.create 64, ref []) in
  let use = function
    | { value = Some (Literal v); term = Const _ as tm; _ } -> add_new used tm v
    | { value = None; variables = Some [var]; term; _ } ->
       add_new patterns term var
    | _ -> ()
  in
  let unknown exact term = { term; exact; value = None; variables = None } in
  let known exact term value variables =
    { term; exact; value = Some value; variables }
  in
  let yes = Lazy.from_val true and no = Lazy.from_val false in
  let all_variables args =
    List.fold_left
      (fun vars arg ->
         match vars, arg.variables with
         | Some vars, Some vars' -> Some (List.sort_uniq compare (vars @ vars'))
         | _ -> None)
      (Some []) args
  in
  let argument arg =
    Lazy.from_val (Option.default (Term arg.term) arg.value)
  in
  (* The reading of [tm] and of its subterms.  States the values of the
     operations.  [ctx] has the variables that are types. *)
  let rec visit ctx tm =
    match tm with
    | Const _ | App _ ->
       let (hd, terms) = flatten_app tm in
       let args = List.map (visit ctx) terms in
       begin match hd with
       | Const name -> visit_app ctx name (head name) args
       | _ -> List.iter use args; unknown no tm
       end
    | Equal(x, y) ->
       use (visit ctx x);
       use (visit ctx y);
       unknown no tm
    | Quant(_, (name, _, body)) ->
       use (visit (type_variable name body @ ctx) body);
       unknown no tm
    | Var _ -> unknown yes tm
    | _ -> unknown no tm
  and visit_app ctx name head args =
    let terms = List.map (fun arg -> arg.term) args in
    let term = mk_long_app (Const name) terms in
    let exact =
      lazy (List.for_all (fun arg -> Lazy.force arg.exact) args
            && Coq_erasure.keeps_arguments ctx name terms)
    in
    match head with
    | Value v -> known yes term (Literal v) (Some [])
    | Type -> known exact term (Term term) (all_variables args)
    | Constructor c ->
       List.iter use args;
       known exact term (Data (c, List.map argument args)) (all_variables args)
    | Operation (c, types) when Lazy.force exact ->
       begin match Hashtbl.find_opt results term with
       | Some result -> result
       | None -> operate ctx c types term args
       end
    | _ -> List.iter use args; unknown exact term
  and operate ctx c types term args =
    let args = type_arguments types args in
    let variables = all_variables args in
    let evaluate () =
      let v =
        List.fold_left (fun f arg -> apply f (argument arg)) (constant c) args
      in
      (v, try Some (to_term v) with No_value -> None)
    in
    match bounded evaluate with
    | (Elements _ as v, _) -> known yes term v variables
    | (v, tm) ->
       List.iter use args;
       let fits = charge term tm in
       begin match Option.map (visit ctx) (if fits then tm else None) with
       | Some ({ exact = lazy true; term = tm; _ } as result) ->
          let eq = mk_eq term tm in
          let vars = List.map (fun x -> (x, type_any)) (get_free_varnames eq) in
          equations := mk_long_forall vars eq :: !equations;
          Hashtbl.add results term result;
          result
       | _ -> known yes term v variables
       end
    | exception No_value ->
       let is_open = match variables with Some (_ :: _) -> true | _ -> false in
       if variables = Some [] then ignore (charge term None);
       (* The value of an operation is stated with those of its parts. *)
       List.iter (fun arg -> if not is_open || arg.value <> None then use arg) args;
       { (unknown yes term) with
         variables = if is_open then variables else None }
  (* A variable gets the type of the argument in whose place it is. *)
  and type_arguments types args =
    match types, args with
    | Some ty :: types, ({ term = Var x; _ } as arg) :: args ->
       { arg with variables = Some [(x, ty)] } :: type_arguments types args
    | _ :: types, arg :: args -> arg :: type_arguments types args
    | _ -> args
  (* Whether there is room for a term and its value.  A term without a value
     takes the room that it would need, so that few are tried. *)
  and charge term tm =
    (* A new literal is written again in its type and in its code. *)
    let copies = 2 + Transl_structural.bit_width (Hashtbl.length literals) in
    let cost =
      written_size 1 term + Option.cata (written_size copies) 0 tm
    in
    let fits = cost <= !room in
    if fits then room := !room - cost else full := true;
    fits
  in
  List.iter (fun (_, formula) -> use (visit [] formula)) axioms;
  (* A lemma about an operation may be used at any literal.  Only the terms with
     one variable are instantiated. *)
  let used = List.rev !(snd used) in
  List.iter
    (fun (tm, (x, ty)) ->
       full := false;
       List.iter
         (fun (literal, v) ->
            if not !full && literal_type v = ty then
              ignore (visit [] (simple_subst x literal tm)))
         used)
    (List.rev !(snd patterns));
  let typed =
    Hashtbl.fold (fun tm v typed -> (literal_type v, tm) :: typed) literals []
    |> List.sort compare
  in
  let typings = List.map (fun (ty, tm) -> mk_hastype tm (Const(ty))) typed in
  let distinct ty =
    let terms = List.filter (fun (ty', _) -> ty' = ty) typed in
    Transl_structural.add_discrimination ty (List.length terms)
      (List.mapi (fun i (_, tm) -> (i, string_of_int i, [], tm)) terms)
    |> Transl_state.extract_axioms |> List.map snd
  in
  List.rev !equations @ typings
  @ List.concat_map distinct (List.sort_uniq String.compare (List.map fst typed))
  |> List.mapi
       (fun i fact -> mk_axiom ("_HAMMER_COQ_LITERAL_" ^ string_of_int i) fact)
