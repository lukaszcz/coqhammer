(* Convert hhterm to coqterm *)

open Hammer_lib
open Hh_term
open Coqterms
open Coq_transl_opts

(* Canonical names of the core logical constants, resolved through the
   registered references so that they match the names produced by
   [hhterm_of_global] on any Rocq version. *)
let logic_True = lazy (Hhutils.lib_ref_name "core.True.type")
let logic_False = lazy (Hhutils.lib_ref_name "core.False.type")
let logic_and = lazy (Hhutils.lib_ref_name "core.and.type")
let logic_or = lazy (Hhutils.lib_ref_name "core.or.type")
let logic_not = lazy (Hhutils.lib_ref_name "core.not.type")
let logic_iff = lazy (Hhutils.lib_ref_name "core.iff.type")
let logic_eq = lazy (Hhutils.lib_ref_name "core.eq.type")
let logic_ex = lazy (Hhutils.lib_ref_name "core.ex.type")
let logic_all = lazy (Hhutils.lib_ref_name "core.all")

(* A case predicate is type-level CIC data.  In particular, its scrutinee binder
   records the instantiated inductive type.  Do not lower logical
   inductives to FOL syntax while converting it, or case compilation loses the
   parameters of matches on [ex], [or], and similar propositions. *)
let preserving_case_predicate = ref false

let with_case_predicate f = Hhlib.with_ref preserving_case_predicate true f

(***************************************************************************************)
(* Check input *)

let is_valid_name name =
  not (is_logop name) && not (Atp_names.is_generated_name name)
let check_name name = if not (is_valid_name name) then failwith ("check_name: " ^ name) else ()

(***************************************************************************************)
(* Convert input to coqterms *)

let to_coqsort kind =
  match kind with
  | Comb(Id "$Sort", Id "$Prop") -> SortProp
  | Comb(Id "$Sort", Id "$Type") -> SortType
  | Comb(Id "$Sort", Id "$Set") -> if opt_set_to_type then SortType else SortSet
  | _ -> SortType
(* the last case may happen with e.g.: Let U := Type. Variable A : U. Variable x : A. *)

(* The elements of a raw [$ConstrArray], [$NameArray] or [$IntArray], each
   read by [f], prepended to [acc]. *)
let rec build_lst f (trm : hhterm) acc =
  match trm with
  | Comb(trm2, arg) ->
    build_lst f trm2 ((f arg) :: acc)
  | Id "$ConstrArray" | Id "$NameArray" | Id "$IntArray" ->
    acc
  | _ ->
    failwith "to_coqterm: build_lst"

let name_to_str = function
  | Comb(Id "$Name", Id name) -> check_name name; name
  | _ -> failwith "name_to_str"

let int_to_int = function
  | Id n -> int_of_string n
  | _ -> failwith "int_to_int"

(* A raw [fix] or [cofix]: its head ([$Fix] applied to the indices of the
   recursive arguments, or [$CoFix]), the index of the selected component,
   its block ([$PrecDeclaration]), and the block's names, types and bodies. *)
let dest_fix tm =
  match tm with
  | Comb(Comb(((Comb(Id "$Fix", _) | Id "$CoFix") as head), Id index),
         (Comb(Comb(Comb(Id "$PrecDeclaration", names), types), bodies)
          as block)) ->
     Some (head, index, block, names, types, bodies)
  | _ ->
     None

let rec fixpoint_block tm =
  match tm with
  | Comb((Comb(Comb(Id "$Lambda", _), _) as binder), body) ->
     Option.map
       (fun (names, k, at) -> (names, k, fun j -> Comb(binder, at j)))
       (fixpoint_block body)
  | _ ->
     Option.map
       (fun (head, index, block, names, _, _) ->
          (build_lst name_to_str names [], int_of_string index,
           fun j -> Comb(Comb(head, Id (string_of_int j)), block)))
       (dest_fix tm)

(* Whether [to_coqterm] converts the inductive [name] to the equality [=]
   of the translation: Leibniz equality outside a case predicate, when
   [opt_translate_eq] is set. *)
let lowered_to_equation name =
  not !preserving_case_predicate && opt_translate_eq
  && name = Lazy.force logic_eq

(* A primitive literal is a constant named by its value, the same at each
   occurrence.  Distinct values have distinct names: 17 digits determine a
   float, 0 and -0 differ, and nan is one value. *)
let int_prefix = "$int_"
let float_prefix = "$float_"
let string_prefix = "$string_"

let literal_name tm =
  match Constr.kind tm with
  | Constr.Int n -> Some (int_prefix ^ Uint63.to_string n)
  | Constr.Float n -> Some (float_prefix ^ Float64.to_string n)
  | Constr.String s -> Some (string_prefix ^ Pstring.to_string s)
  | _ -> None

let literal_value name =
  let int_value s = Constr.mkInt (Uint63.of_int64 (Int64.of_string s)) in
  let float_value = function
    | "neg_infinity" -> Constr.mkFloat (Float64.of_float neg_infinity)
    | s -> Constr.mkFloat (Float64.of_string s)
  in
  let string_value s = Constr.mkString (Pstring.unsafe_of_string s) in
  List.find_map
    (fun (prefix, value) ->
       if String.starts_with ~prefix name then
         Some (value (Hhlib.drop_prefix name prefix))
       else
         None)
    [ (int_prefix, int_value); (float_prefix, float_value);
      (string_prefix, string_value) ]

let converted_literal = ref false

let clear () = converted_literal := false

let rec to_coqterm tm =
  match tm with
  | Comb(Comb(Id "$Ind", Id name), _)
      when not !preserving_case_predicate && name = Lazy.force logic_True ->
    Const("$True")

  | Comb(Comb(Id "$Ind", Id name), _)
      when not !preserving_case_predicate && name = Lazy.force logic_False ->
    Const("$False")

  | Comb(Comb(Id "$Ind", Id name), _)
      when not !preserving_case_predicate && name = Lazy.force logic_and ->
    Const("&")

  | Comb(Comb(Id "$Ind", Id name), _)
      when not !preserving_case_predicate && name = Lazy.force logic_or ->
    Const("|")

  | Comb(Id "$Const", Id name)
      when not !preserving_case_predicate && name = Lazy.force logic_not ->
    Const("~")

  | Comb(Id "$Const", Id name)
      when not !preserving_case_predicate && name = Lazy.force logic_iff ->
    Const("<=>")

  | Comb(Comb(Id "$Ind", Id name), _) when lowered_to_equation name ->
    Const("=")

  | Comb(Comb(Id "$App", Comb(Comb(Id "$Ind", Id name), _)),
         Comb(Comb(Id "$ConstrArray", _),
              Comb(Comb(Comb(Id "$Lambda", Comb(Id "$Name", Id varname)), vartype), body)))
      when not !preserving_case_predicate && name = Lazy.force logic_ex ->
    Quant("?", (varname, to_coqterm vartype, to_coqterm body))

  | Comb(Comb(Id "$App", Comb(Id "$Const", Id name)),
         Comb(Comb(Id "$ConstrArray", _),
              Comb(Comb(Comb(Id "$Lambda", Comb(Id "$Name", Id varname)), vartype), body)))
      when not !preserving_case_predicate && name = Lazy.force logic_all ->
    Quant("!", (varname, to_coqterm vartype, to_coqterm body))

  | Comb(Id "$App", Comb(Comb(Id "$Ind", Id name), _))
      when not !preserving_case_predicate && name = Lazy.force logic_ex ->
    Const("?")

  | Comb(Id "$Const", Id name)
      when not !preserving_case_predicate && name = Lazy.force logic_all ->
    Const("!")

  | Comb(Id "$Rel", Id num) ->
    Var(num)

  | Comb(Id "$Const", Id name) ->
    check_name name;
    Const(name)

  | Comb(Id "$Var", Id name) ->
    check_name name;
    Const(name)

  | Comb(Comb(Id "$App", left), args) ->
    let rec build_app left args =
      match args with
      | Comb(args2, arg) ->
        App(build_app left args2, to_coqterm arg)
      | Id "$ConstrArray" ->
        to_coqterm left
      | _ ->
        failwith "to_coqterm: build_app"
    in
    build_app left args

  | Comb(Comb(Comb(Id "$Lambda", Comb(Id "$Name", Id varname)), vartype), body) ->
    check_name varname;
    Lam(varname, to_coqterm vartype, to_coqterm body)

  | Comb(Comb(Comb(Comb(Id "$Case", Comb(Comb(Comb(Comb(Id "$CaseInfo",
                                                   Comb(Comb(Id "$Ind", Id indname), _)),
                                                   Id npar), _ndecls_arr), nargs_arr)),
                   return_type_lam),
              matched_term), cases) ->
    let rec parse_cases cases nargs_arr acc =
      match cases, nargs_arr with
      | Id "$ConstrArray", Id "$IntArray" -> acc
      | Comb(cases2, c), Comb(nargs_arr2, Id nargs) ->
        parse_cases cases2 nargs_arr2 ((int_of_string nargs, to_coqterm c) :: acc)
      | _ -> failwith "parse_cases"
    in
    check_name indname;
    Case(indname, to_coqterm matched_term, to_coqterm return_type_lam,
         to_case_predicate return_type_lam, int_of_string npar,
         parse_cases cases nargs_arr [])

  | Comb(Comb(Comb(Comb(Id "$LetIn", Comb(Id "$Name", Id varname)), value), vartype), body) ->
    check_name varname;
    Let(to_coqterm value, (varname, to_coqterm vartype, to_coqterm body))

  | Comb(Comb(Id "$Construct", _), Id constrname) ->
    check_name constrname;
    Const(constrname)

  | Comb(Comb(Id "$Cast", trm), ty) ->
    Cast(to_coqterm trm, to_coqterm ty)

  | Comb(Comb(Comb(Id "$Prod", Comb(Id "$Name", Id varname)), vartype), body) ->
    check_name varname;
    Prod(varname, to_coqterm vartype, to_coqterm body)

  | Comb(Id "$Sort", Id "$Prop") ->
    SortProp

  | Comb(Id "$Sort", Id "$Set") ->
    if opt_set_to_type then SortType else SortSet

  | Comb(Id "$Sort", Id "$Type") ->
    SortType

  | Comb(Comb(Id "$Ind", Id indname), _) ->
    check_name indname;
    Const(indname)

  | Comb(Comb(Comb(Id "$Proj", _), _), _) ->
     Const("unsupported__" ^ unique_id ())
  (* TODO: primitive projections not really supported *)
  | Comb(Id "$Literal", Id name) ->
     converted_literal := true;
     Const(name)
  | _ ->
     match dest_fix tm with
     | Some (head, result_index, _, names, types, bodies) ->
        let cft, recargs =
          match head with
          | Comb(Id "$Fix", recargs) -> CoqFix, build_lst int_to_int recargs []
          | _ -> CoqCoFix, []
        in
        Fix(cft, int_of_string result_index, recargs,
            build_lst name_to_str names [], build_lst to_coqterm types [],
            build_lst to_coqterm bodies [])
     | None ->
        print_endline (string_of_hhterm tm);
        failwith ("to_coqterm")

and to_case_predicate tm =
  match tm with
  | Comb(Comb(Comb(Id "$Lambda", Comb(Id "$Name", Id varname)), vartype), body) ->
     check_name varname;
     Lam(varname, with_case_predicate (fun () -> to_coqterm vartype),
         to_case_predicate body)
  | _ -> to_coqterm tm

let equality_carrier ty =
  match ty with
  | Comb(Comb(Id "$App", Comb(Comb(Id "$Ind", Id name), _)),
         Comb(Comb(Comb(Id "$ConstrArray", carrier), _), _))
       when lowered_to_equation name ->
     Some (to_coqterm carrier)
  | _ -> None

let to_coqdef (def : hhdef) =
  match def with
  | (Comb(Comb(Id "$Ind", Id indname), Id params_num), _, kind, _, arity) ->
      (* Search filters apply to each global independently. Exhaustiveness and
         case branch numbers both need the kernel's full constructor order. *)
      let ind = Hhutils.get_inductive indname in
      let constrs =
        List.init (Hhutils.get_ind_nconstrs ind)
          (fun i -> Hhutils.get_global_name (Names.GlobRef.ConstructRef (ind, i + 1)))
      in
      log 2 ("to_coqdef: " ^ indname);
      (indname, IndType(indname, constrs, int_of_string params_num),
       to_coqterm (force_hhterm arity), to_coqsort kind)
  | (Comb(Id "$Const", Id name), _, Comb(Id "$Sort", Id "$Prop"), ty, _) ->
      log 2 ("to_coqdef (omit proof): " ^ name);
      (name, Const(name), to_coqterm (force_hhterm ty), SortProp)
  | (Comb(Id "$Const", Id name), opaque, kind, ty, prf) ->
    begin
      log 2 ("to_coqdef: " ^ name);
      let prf =
        if opaque then
          Const(name)
        else
          let vp = force_hhterm prf in
          match vp with
          | Id "$Axiom" ->
             Const(name)
          | _ ->
             to_coqterm vp
      in
      (name, prf, to_coqterm (force_hhterm ty), to_coqsort kind)
    end
  | (Comb(Comb(Id "$Construct", _), Id constrname), _, kind, ty, _) ->
      log 2 ("to_coqdef: " ^ constrname);
      (constrname, Const(constrname), to_coqterm (force_hhterm ty), to_coqsort kind)
  | _ ->
      failwith ("to_coqdef: " ^ get_hhdef_name def)
