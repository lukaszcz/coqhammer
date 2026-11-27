(* The census of a hooked goal.

   Everything is read on the coqterms of [Defhash], after [Coq_convert] and
   the adjustments of [Coq_transl.reinit]: an equation is [Equal], and the
   logical inductives and connectives that [Coq_convert] lowers are FOL
   formers, so none of them is an inductive here and no field counts them.
   The declarations are read through [Coq_erasure], so that the census and
   the translation agree on what an informative index, a saturated
   occurrence, a classification and a head reduction are.

   The goal is the statement of the hooked goal and its context, the
   hypotheses of the goal in Rocq.  Its hypotheses are:
   * every entry of its context, a local assumption or a local definition, at
     its type;
   * every binder of the prefix of products of the statement, a variable or
     a premise, at its type.  The prefix is peeled syntactically: no
     definition is unfolded, so [~ P] or a defined predicate stays whole.
   A hypothesis is in a family when its type is a [saturated_occurrence] of
   the family, that is after the budgeted head reduction; a type that
   mentions a family only below its head (a premise [P (ev n)], a product
   [forall m, ev m]) puts the hypothesis in no family.  Each hypothesis
   counts at most once in each field.

   An occurrence is an application node [I a1 ... ak] (k >= 0, the whole
   spine) whose head is an inductive of [Defhash], anywhere in the statement
   (binder types included), in the type of a context entry or in the body of
   a local definition, scanned on the terms as they are, without reduction;
   a case predicate is read in the form the translator translates, not in
   its raw form.  Nested occurrences count each.

   The fields:
   * [families]: the inductives that have an occurrence or a hypothesis in
     them and at least one informative index position, a position that
     [Coq_erasure.term_index_mask] holds a term at the declaration's own
     parameters: an index whose type is neither a proposition nor a sort.
   * [ctor_headed_families]: those with a constructor whose result index, as
     [Coq_erasure.constructor_index_data] gives it, is constructor-headed at
     an informative position.  These positions are the family's
     constructor positions.  A term is constructor-headed when its
     [budgeted_whnf] is a saturated application of a constructor of an
     inductive that is not [Prop]-sorted.
   * [hyp_pred], [hyp_data]: the hypotheses in a family of
     [ctor_headed_families], counted in [hyp_pred] when the family is
     [Prop]-sorted and in [hyp_data] otherwise; a hypothesis in a data family
     counts only when [classify] reports [CRegular] at the hypothesis's
     parameters.
   * [hyp_pred_at_ctor], [hyp_data_at_ctor]: of those, the ones with a
     constructor-headed actual index at a constructor position.  The index
     is read as the budgeted head reduction of the translator leaves it: a
     redex it does not reduce, such as a primitive projection of a record
     literal, is not constructor-headed.
   * [hyp_single_ctor]: the hypotheses in a family of [families] that has
     exactly one constructor, under the same [CRegular] condition for a data
     family.
   * [compound_params]: the occurrences of an inductive with all its
     parameters given, one of which, declared with a sort as its type, is an
     application.
   * [expanded_in_term_position]: the arguments of an application, not
     headed by a FOL former, that are a [saturated_occurrence] which
     [classify] reports as [CEnum], [CSubset] or [CEmpty]; a binder's type is
     no argument.
   * [poly_pred_tyvar]: the occurrences of a [Prop]-sorted inductive with
     all its parameters given, one of which, declared with a sort as its
     type, is a variable: a binder or an entry of the context.
   * [prop_as_type_param]: the occurrences of an inductive with all its
     parameters given, one of which, declared with [Type] or [Set] as its
     type, is a proposition ([Coq_typing.check_prop]).
   * [errors]: the items that could not be counted, each of which then
     counts as zero: the lookup of the statement or of a context entry, a
     hypothesis, an occurrence, an argument, the scan of a term, the
     declaration of an inductive, once per goal, after which none of its
     occurrences or hypotheses counts, and the constructors of an inductive,
     once per goal, after which the inductive is in no
     [ctor_headed_families] and none of its hypotheses counts, though it is
     in [families] by its declaration.  Every count of a row with errors is
     therefore a lower bound, relative to the verdict of [classify]: a data
     hypothesis counts when [classify] reports [CRegular], which is also its
     answer when the classification itself fails, the translator's own
     fallback. *)

open Hammer_lib
open Coqterms

(* The classification and the constructor indices are read as the
   translator reads them. *)
let siblings = Coq_transl.index_siblings

type counts = {
  families : string list;
  ctor_headed_families : string list;
  hyp_pred : int;
  hyp_data : int;
  hyp_pred_at_ctor : int;
  hyp_data_at_ctor : int;
  hyp_single_ctor : int;
  compound_params : int;
  expanded_in_term_position : int;
  poly_pred_tyvar : int;
  prop_as_type_param : int;
  errors : int;
}

(* What the census reads of an inductive's declaration.  [ctor_positions]
   is [None] when the constructors cannot be read. *)
type declaration = {
  prop : bool;
  params_num : int;
  param_types : coqterm list;
  constructors : int;
  informative : bool;
  ctor_positions : int list option;
}

type state = {
  hyp_names : string list;
  declarations : (string, declaration option) Hashtbl.t;
  mutable counts : counts;
}

let header =
  String.concat "\t"
    ["goal"; "families"; "ctor_headed_families"; "hyp_pred"; "hyp_data";
     "hyp_pred_at_ctor"; "hyp_data_at_ctor"; "hyp_single_ctor"; "compound_params";
     "expanded_in_term_position"; "poly_pred_tyvar"; "prop_as_type_param"; "errors"]

(* The names of a family list are inductive names, which hold no blank, TAB
   or comma. *)
let row name c =
  String.concat "\t"
    ([name; String.concat "," c.families; String.concat "," c.ctor_headed_families] @
     List.map string_of_int
       [c.hyp_pred; c.hyp_data; c.hyp_pred_at_ctor; c.hyp_data_at_ctor; c.hyp_single_ctor;
        c.compound_params; c.expanded_in_term_position; c.poly_pred_tyvar;
        c.prop_as_type_param; c.errors])

let empty = {
  families = []; ctor_headed_families = [];
  hyp_pred = 0; hyp_data = 0; hyp_pred_at_ctor = 0; hyp_data_at_ctor = 0;
  hyp_single_ctor = 0; compound_params = 0; expanded_in_term_position = 0;
  poly_pred_tyvar = 0; prop_as_type_param = 0; errors = 0;
}

let failed = { empty with errors = 1 }

let update st f = st.counts <- f st.counts

let incr_if b n = if b then n + 1 else n

(* [Some (f ())], or [None] and one more error when it raises. *)
let guarded_value st f =
  try Some (f ()) with
  | Sys.Break as e -> raise e
  | _ -> update st (fun c -> { c with errors = c.errors + 1 }); None

(* [f ()], or one more error when it raises. *)
let guarded st f = ignore (guarded_value st f)

let add_family st name =
  if not (List.mem name st.counts.families) then
    update st (fun c -> { c with families = name :: c.families })

let add_ctor_headed st name =
  if not (List.mem name st.counts.ctor_headed_families) then
    update st (fun c -> { c with ctor_headed_families = name :: c.ctor_headed_families })

let constructor_headed tm =
  match flatten_app (Coq_erasure.budgeted_whnf tm) with
  | Const cname, args when Coq_typing.is_constructor cname ->
      let ty = coqdef_type (Defhash.find cname) in
      List.length args = Coq_erasure.telescope_length ty &&
      begin match Coq_typing.get_type_app_target ty with
      | Const indname ->
          begin match Coq_erasure.get_inductive indname with
          | Some (_, _, ind_ty, ind_sort) -> not (Coq_erasure.is_prop_inductive ind_sort ind_ty)
          | None -> false
          end
      | _ -> false
      end
  | _ -> false

(* The constructor positions among the informative positions [informative]
   of an inductive with the constructors [constrs], at its own parameters
   [params]. *)
let constructor_positions params params_num constrs informative =
  if informative = [] then
    []
  else
    let patterns =
      List.map
        (fun cname ->
           fst (Coq_erasure.constructor_index_data ~siblings
                  params params_num cname))
        constrs
    in
    List.filter
      (fun pos ->
         List.exists
           (fun pats ->
              match List.nth_opt pats pos with
              | Some pat -> constructor_headed pat
              | None -> false)
           patterns)
      informative

(* The declaration of the inductive [(constrs, params_num, ind_ty,
   ind_sort)]; its constructors are read apart, so that a failure there is
   one error and leaves the rest of the declaration. *)
let read_declaration st (constrs, params_num, ind_ty, ind_sort) =
  let formals = Coq_typing.get_type_args ind_ty in
  let param_formals = Hhlib.take params_num formals in
  let params = mk_vars param_formals in
  let index_formals = Coq_erasure.index_formals_of formals params params_num in
  let mask = Coq_erasure.term_index_mask (List.rev param_formals) index_formals in
  let informative =
    List.concat (List.mapi (fun pos keep -> if keep then [pos] else []) mask)
  in
  let prop = Coq_erasure.is_prop_inductive ind_sort ind_ty in
  let ctor_positions =
    guarded_value st (fun () -> constructor_positions params params_num constrs informative)
  in
  { prop;
    params_num;
    param_types = List.map snd param_formals;
    constructors = List.length constrs;
    informative = informative <> [];
    ctor_positions }

(* The declaration of [name] when it is an inductive, read once per goal; a
   declaration that cannot be read is one error, and [None] from then on. *)
let declaration st name =
  match Hashtbl.find_opt st.declarations name with
  | Some decl -> decl
  | None ->
      let decl =
        match guarded_value st (fun () -> Coq_erasure.get_inductive name) with
        | Some (Some ind) -> guarded_value st (fun () -> read_declaration st ind)
        | Some None | None -> None
      in
      Hashtbl.add st.declarations name decl;
      decl

let is_ctor_headed decl =
  match decl.ctor_positions with
  | Some (_ :: _) -> true
  | Some [] | None -> false

let is_variable st = function
  | Var _ -> true
  | Const name -> List.mem name st.hyp_names
  | _ -> false

let is_app = function
  | App _ -> true
  | _ -> false

let occurrence st ctx name args =
  match declaration st name with
  | None -> ()
  | Some decl ->
      if decl.informative then add_family st name;
      if is_ctor_headed decl then add_ctor_headed st name;
      if List.length args >= decl.params_num then
        guarded st begin fun () ->
          let params = List.combine decl.param_types (Hhlib.take decl.params_num args) in
          let sort_params = List.filter (fun (ty, _) -> Coq_erasure.is_sort ty) params in
          let compound = List.exists (fun (_, arg) -> is_app arg) sort_params in
          let tyvar = decl.prop && List.exists (fun (_, arg) -> is_variable st arg) sort_params in
          let prop_param =
            List.exists
              (fun (ty, arg) ->
                 (ty = SortType || ty = SortSet) && Coq_typing.check_prop ctx arg)
              params
          in
          update st (fun c ->
              { c with compound_params = incr_if compound c.compound_params;
                       poly_pred_tyvar = incr_if tyvar c.poly_pred_tyvar;
                       prop_as_type_param = incr_if prop_param c.prop_as_type_param })
        end

let term_position st ctx arg =
  guarded st begin fun () ->
    match Coq_erasure.saturated_occurrence arg with
    | Some (name, params, _) ->
        begin match Coq_erasure.classify ~siblings ctx name params with
        | Coq_erasure.CEnum _ | Coq_erasure.CSubset _ | Coq_erasure.CEmpty ->
            update st (fun c ->
                { c with expanded_in_term_position = c.expanded_in_term_position + 1 })
        | Coq_erasure.CPropSingleton | Coq_erasure.CRegular -> ()
        end
    | None -> ()
  end

(* Every occurrence and every argument of an application in [tm], whose free
   variables [ctx] binds. *)
let rec scan st ctx tm =
  let (head, args) = flatten_app tm in
  begin match head with
  | Const name -> occurrence st ctx name args
  | _ -> ()
  end;
  if args <> [] then
    begin
      begin match head with
      | Const name when is_logop name -> ()
      | _ -> List.iter (term_position st ctx) args
      end;
      begin match head with
      | Const _ | Var _ -> ()
      | _ -> scan st ctx head
      end;
      List.iter (scan st ctx) args
    end
  else
    match tm with
    | Var _ | Const _ | SortProp | SortSet | SortType | IndType _ | App _ -> ()
    | Lam (name, ty, body) | Prod (name, ty, body) | Quant (_, (name, ty, body)) ->
        scan st ctx ty;
        scan st ((name, ty) :: ctx) body
    | Let (value, (name, ty, body)) ->
        scan st ctx value;
        scan st ctx ty;
        scan st ((name, ty) :: ctx) body
    | Case (_, matched, return_type, _, _, branches) ->
        scan st ctx matched;
        scan st ctx return_type;
        List.iter (fun (_, branch) -> scan st ctx branch) branches
    | Cast (term, ty) ->
        scan st ctx term;
        scan st ctx ty
    | Fix (_, _, _, names, types, bodies) ->
        List.iter (scan st ctx) types;
        let ctx2 = List.rev_append (List.combine names types) ctx in
        List.iter (scan st ctx2) bodies
    | Equal (x, y) ->
        scan st ctx x;
        scan st ctx y

let hypothesis st ctx ty =
  guarded st begin fun () ->
    match Coq_erasure.saturated_occurrence ty with
    | None -> ()
    | Some (name, params, indices) ->
        match declaration st name with
        | Some decl when decl.informative ->
            add_family st name;
            if is_ctor_headed decl then add_ctor_headed st name;
            begin match decl.ctor_positions with
            | Some ctor_positions
              when decl.prop ||
                   Coq_erasure.classify ~siblings ctx name params =
                   Coq_erasure.CRegular ->
                if ctor_positions <> [] then
                  begin
                    let at_ctor =
                      List.exists
                        (fun pos ->
                           match List.nth_opt indices pos with
                           | Some index -> constructor_headed index
                           | None -> false)
                        ctor_positions
                    in
                    if decl.prop then
                      update st (fun c ->
                          { c with hyp_pred = c.hyp_pred + 1;
                                   hyp_pred_at_ctor = incr_if at_ctor c.hyp_pred_at_ctor })
                    else
                      update st (fun c ->
                          { c with hyp_data = c.hyp_data + 1;
                                   hyp_data_at_ctor = incr_if at_ctor c.hyp_data_at_ctor })
                  end;
                if decl.constructors = 1 then
                  update st (fun c -> { c with hyp_single_ctor = c.hyp_single_ctor + 1 })
            | _ -> ()
            end
        | _ -> ()
  end

let rec prefix st ctx = function
  | Prod (name, ty, body) ->
      hypothesis st ctx ty;
      prefix st ((name, ty) :: ctx) body
  | _ -> ()

let census goal hyps =
  let st = { hyp_names = hyps; declarations = Hashtbl.create 64; counts = empty } in
  let lookup name f =
    let def = ref None in
    guarded st (fun () -> def := Some (Defhash.find name));
    Option.iter f !def
  in
  List.iter
    (fun name ->
       lookup name
         (fun (_, value, ty, _) ->
            hypothesis st [] ty;
            guarded st (fun () -> scan st [] ty);
            if value <> Const name then guarded st (fun () -> scan st [] value)))
    hyps;
  lookup goal
    (fun (_, _, ty, _) ->
       prefix st [] ty;
       guarded st (fun () -> scan st [] ty));
  let c = st.counts in
  { c with families = List.sort String.compare c.families;
           ctor_headed_families = List.sort String.compare c.ctor_headed_families }
