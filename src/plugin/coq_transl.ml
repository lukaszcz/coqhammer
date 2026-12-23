(* Translation from Coq to FOL: the axioms of the declarations, by name, and
   the problems made of them.  This module owns the life of the state: it
   calls the clear functions of the others. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Hh_term
open Transl_state
open Transl_terms
open Transl_structural
open Transl_inverse
open Transl_local_facts

(***************************************************************************************)
(* Adjust variable names *)

let adjust_varnames =
  let rename_abs n (vname, ty, body) =
    (string_of_int n ^ "_" ^ vname, ty, body)
  in
  map_coqterm0
    begin fun n ctx tm ->
      match tm with
      | Var(x) ->
        let i = int_of_string x - 1
        in
        let nthctx = List.nth ctx i
        in
        let vname = fst nthctx
        in
        Var(string_of_int (n - 1 - i) ^ "_" ^ vname)
      | Lam a ->
          Lam (rename_abs n a)
      | Prod a ->
          Prod (rename_abs n a)
      | Quant(op, a) ->
          Quant(op, rename_abs n a)
      | Let(value, a) ->
          Let(value, rename_abs n a)
      | Fix(cft, m, recargs, names, types, bodies) ->
          let names2 =
            List.rev
              (fst
                 (List.fold_left
                    (fun (acc, k) name -> ((string_of_int k ^ "_" ^ name) :: acc, k + 1))
                    ([], n)
                    names))
          in
          Fix(cft, m, recargs, names2, types, bodies)
      | _ ->
          tm
    end

(***************************************************************************************)
(* Adjust logical operators *)

let adjust_logops =
  map_coqterm
    begin fun ctx tm ->
      match tm with
      | App(Const(op), Lam a) when op = "!" || op = "?" ->
        Quant(op, a)
      | App(App(App(Const("="), ty), x), y) ->
        Equal(x, y)
      | _ ->
        tm
    end

(***************************************************************************************)
(* Initialization *)

(* The caches of facts about declarations.  None records which [Defhash]
   entries it was read from, so all are dropped whole wherever the [Defhash]
   population changes ([reinit], [remove_def], [cleanup]) and rebuilt
   lazily.  A stale entry is unsound, not merely stale: a constructorhood
   bit answered `no' before the inductive was admitted, or the telescope of
   a re-translated declaration, feeds rigid-clash pruning, which may then
   prune a reachable branch. *)
let clear_declaration_caches () =
  Coq_erasure.clear ();
  Coq_typing.clear_constructor_hash ();
  Transl_case.clear_declarations ();
  Transl_inverse.clear_declarations ()

let adjust tm =
  let tm = adjust_logops (adjust_varnames tm) in
  if opt_simpl then simpl tm else tm

let reinit (lst : hhdef list) =
  let conv h = coqdef_map adjust (Coq_convert.to_coqdef h) in
  let rec add_defs lst =
    match lst with
    | h :: t ->
      let name = get_hhdef_name h in
      if not (Defhash.mem name) then
        Defhash.add_lazy ~source:h name (lazy (conv h));
      add_defs t
    | [] ->
        ()
  in
  log 1 "Reinitializing...";
  set_local_hypotheses [];
  (* Two goals may bind a hypothesis of the same name at different types,
     and a constant absent from one goal's premises is classified as
     informative and not a constructor, so the declaration caches do not
     survive a new population. *)
  clear_declaration_caches ();
  let hastype_type = mk_fun_ty (Const("$Any")) (mk_fun_ty SortType SortProp) in
  begin
    try
      List.iter Defhash.add logop_defs;
      if opt_hastype then
        Defhash.add ("$HasType", Const("$HasType"), hastype_type, SortType)
    with e when Hammer_errors.recoverable e -> ()
  end;
  add_defs lst

(******************************************************************************)
(* Axioms of declarations *)

(* general axioms for any Coq translation *)
let coq_axioms = [
  ("_HAMMER_COQ_TRUE", Const("$True"));
  ("_HAMMER_COQ_FALSE", App(Const("~"), Const("$False")));
  ("_HAMMER_COQ_TYPE_TYPE", mk_hastype (Const("Type")) (Const("Type")))
] @
  if opt_set_to_type then
    []
  else
    [
      ("_HAMMER_COQ_SET_TYPE", mk_hastype (Const("Set")) (Const("Type")));
      ("_HAMMER_COQ_SET_SUB_TYPE",
       mk_forall "X" type_any
         (mk_impl
            (mk_hastype (Var("X")) (Const("Set")))
            (mk_hastype (Var("X")) (Const("Type")))))
    ]

(* The type that the inductive [name] is declared with, which its entry replaces
   by the arity with all the indices.  Only the declared one matches a guard such
   as [HasType R (relation A)]. *)
let declared_type name =
  match Defhash.source name with
  | Some (_, _, _, ty, _) -> adjust (Coq_convert.to_coqterm (force_hhterm ty))
  | None -> coqdef_type (Defhash.find name)

(* [make ()], or [default] where it fails, so that a part of a declaration or
   a premise that cannot be translated, such as one too deep for the stack,
   does not cost the rest of the problem.  The lifts and cache entries of the
   failed translation are retracted, their axioms being lost.  [part] says what
   is lost. *)
let contained part default make =
  try fst (Hashing.tentative_lifts make)
  with e when Hammer_errors.recoverable e ->
    if !Opt.debug_mode then
      Msg.info
        ("Cannot translate " ^ part ^ ": " ^
           match e with
           | Hammer_errors.HammerError msg -> msg
           | _ -> Printexc.to_string e);
    default

let add_def_axioms ((name, value, ty, srt) as def) =
  debug 2 (fun () -> print_endline ("add_def_axioms: " ^ name));
  match value with
  | IndType(_, constrs, params_num) ->
     if srt = SortProp then
       (prop_to_formula [] ty) >>= fun r ->
       add_axiom (mk_axiom name r)
     else
       begin
         if Coq_typing.check_type_target_is_prop ty then
           begin
             (* Status quo structural axiom: propositional inversion remains
                the exhaustiveness principle used after losing the old
                packaged case split; this is covered by the split/disjunctive
                case interderivability theorem. *)
             add_inverse_and_pattern_rules name ~prop:true >>
             if not opt_omit_toplevel_prop_typing_axioms then
               add_typing_axiom name (declared_type name)
             else
               return ()
           end
        else
          begin
            let skip_refinement_decl = skip_refinement_decl_axioms name in
            (* Structural equations need the telescopes of just their named
               constructors. Exhaustiveness below needs the full inventory. *)
            let available =
              List.mapi (fun ordinal name -> (ordinal, name)) constrs
              |> List.filter (fun (_, name) -> Defhash.mem name)
            in
            (if skip_refinement_decl then
               return ()
             else
               List.fold_left
                 (fun acc (_, c) -> add_injection_axioms params_num c >> acc)
                 (return ()) available) >>
            add_constructor_discrimination name (List.length constrs) available >>
            add_typing_axiom name (declared_type name) >>
            if skip_refinement_decl then
              return ()
            else
              (* Status quo structural axiom: inversion remains the emitted
                 exhaustiveness principle; the split/disjunctive-case
                 interderivability theorem justifies relying on it after the old
                 packaged case disjunction is no longer emitted. *)
              add_inverse_and_pattern_rules name ~prop:false
          end
      end
  | _ ->
     begin
       if srt = SortProp then
         prop_to_formula [] ty >>= fun r ->
         add_axiom (mk_axiom name r)
       else
         add_typing_axiom name ty >>
         contained ("the definition of " ^ name) (return ())
           (fun () -> add_def_eq_axiom def)
     end >>= fun () ->
     contained ("the local fact of " ^ name) (return ())
       (fun () -> add_local_fact name ty)

(***************************************************************************************)
(* Axioms hash *)

module Axhash = struct
  let axhash = Hashtbl.create 1024
  let clear () = Hashtbl.clear axhash
  let add name lst =
    if Hashtbl.mem axhash name then
      failwith ("Axhash.add: " ^ name);
    Hashtbl.add axhash name lst
  let remove name = Hashtbl.remove axhash name
  let mem name = Hashtbl.mem axhash name
  let find name =
    try Hashtbl.find axhash name with Not_found -> failwith ("Axhash.find: " ^ name)
end

(***************************************************************************************)
(* Translation *)

(* [dependencies] with the dependencies of the membership definitions among
   them, in turn: those a definition delivered as it was built, among them
   the definitions whose atoms it states while they were being built. *)
let definition_dependencies dependencies =
  let rec close closed = function
    | [] -> closed
    | dependency :: rest when List.mem dependency closed -> close closed rest
    | dependency :: rest ->
       close (dependency :: closed) (Lift_dependencies.find dependency @ rest)
  in
  close [] dependencies

(* The axioms of the declaration [name], with the membership definitions it
   depends on: a lift or a definition built while a definition was being
   built may state its atom, and carries it as a dependency
   ([membership_definition]). *)
let translate name =
  wf_mark := false;
  proof_case_counter := 0;
  log 1 ("translate: " ^ name);
  let axs =
    Hhlib.with_ref translation_owner name
      (fun () -> extract_axioms (add_def_axioms (Defhash.find name)))
  in
  let dependencies = definition_dependencies (Case_dependencies.find name) in
  List.iter (Case_dependencies.add name) dependencies;
  compose_axioms
    (axs :: List.filter_map (Hashtbl.find_opt definition_bundles) dependencies)

(* A declaration that cannot be translated gets no axioms. *)
let retranslate lst =
  List.iter
    begin fun name ->
      if not (Axhash.mem name) then
        Axhash.add name
          (contained name [] (fun () -> translate name))
    end
    lst

(* With Hammer MutualFixpoints, the siblings of the fixpoint blocks that the
   declarations [lst] are defined as ([Coq_erasure.fixpoint_siblings]): the
   bundle of a definition names them, and states their equations only
   through theirs. *)
let named_siblings lst =
  List.concat_map
    (fun name -> List.filter_map Fun.id (Coq_erasure.fixpoint_siblings name))
    lst

(* The bundles a problem of the declarations [lst] composes besides the
   background axioms, each with its owner: those of [lst], of the siblings
   of their fixpoint blocks and of the structural declarations of both.  Every sibling of a block is added, called or not,
   so one level suffices.  Repeated local facts are left out. *)
let problem_bundles lst =
  let siblings = named_siblings lst in
  retranslate siblings;
  let structural =
    List.filter (fun name -> not (Hashtbl.mem definition_bundles name))
      (List.concat (List.map Case_dependencies.find (lst @ siblings)))
  in
  retranslate structural;
  let bundles =
    List.map (fun name -> (name, Axhash.find name))
      (Hhlib.sort_uniq String.compare (lst @ siblings @ structural))
  in
  if !opt_local_facts then without_repeated_facts bundles else bundles

(* The types of the primitive literals in [axioms].  A literal has no
   declaration that could be selected as a premise. *)
let literal_axioms axioms =
  List.concat_map (fun (_, formula) -> get_const_names formula) axioms
  |> List.sort_uniq String.compare
  |> List.filter_map
       (fun name ->
          Option.map (fun ty -> mk_hastype (Const(name)) (Const(ty)))
            (Coq_convert.literal_type name))
  |> List.mapi
       (fun i typing -> mk_axiom ("_HAMMER_COQ_LITERAL_" ^ string_of_int i) typing)

let get_axioms lst =
  let axioms = compose_axioms (coq_axioms :: List.map snd (problem_bundles lst)) in
  literal_axioms axioms @ axioms

let remove_def name =
  Defhash.remove name;
  Axhash.remove name;
  Case_dependencies.remove name;
  (* Everything attributed to this declaration goes with it.  [remove_def] is
     used together with [reinit] -- not [cleanup] -- to re-translate one
     declaration while keeping the translation caches, so a surviving
     ownership pair would let a later occurrence reuse a lift a fresh process
     would have minted anew, making translation output order-dependent.
     [Lift_dependencies] is keyed by symbol rather than by owner and stays
     consistent with the surviving [coqterm_hash], so it is left alone.

     The caches of the declarations have to go too, whole: none of them records
     which [Defhash] entries it was read from, so there is no way to drop just
     the answers that read this declaration.  Dropping all of them is cheap
     here -- [remove_def] is only ever used before a translation, never inside
     one -- and it is what keeps an answer from surviving the declaration whose
     content the re-translation replaces. *)
  Lift_owners.remove name;
  clear_declaration_caches ()

let cleanup () =
  reset_unique_id ();
  Defhash.clear ();
  set_local_hypotheses [];
  clear_declaration_caches ();
  Axhash.clear ();
  Transl_terms.clear_problem ();
  Transl_state.clear_problem ()

let reinit_problem defs hyps =
  reinit defs;
  set_local_hypotheses (List.rev hyps)

let begin_problem defs hyps =
  cleanup ();
  reinit_problem defs hyps

(******************************************************************************)
(* Output *)

let output_problem_axioms fmt oc name axioms =
  match List.assoc_opt name axioms with
  | None ->
     raise (Hammer_errors.HammerError "The conjecture cannot be translated.")
  | Some conjecture ->
     Tptp_out.write_fol_problem fmt
       (output_string oc)
       (List.remove_assoc name axioms)
       (name, conjecture)

let output_problem fmt oc name deps =
  output_problem_axioms fmt oc name (get_axioms (name :: deps))

let write_problem files name deps =
  let axioms = get_axioms (name :: deps) in
  List.iter
    begin fun (fmt, fname) ->
      let oc = open_out fname in
      (* [flush] inside the body so a write error still reaches the caller,
         which [close_out_noerr] in the finally would swallow. *)
      Fun.protect ~finally:(fun () -> close_out_noerr oc)
        (fun () -> output_problem_axioms fmt oc name axioms; flush oc)
    end
    files

let speculation_stats = Transl_state.speculation_stats
