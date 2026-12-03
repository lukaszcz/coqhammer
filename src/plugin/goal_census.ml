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
     fallback.

   The second set of fields is read from the translation, with Hammer
   PredicatePatternRules, DataPatternRules and LocalFacts set for its own
   work and then restored ([census_scope]); it reads what the translation
   computes, through the functions that its diagnostics print
   ([Hammer_spec_cover], the decision log):
   * [family_covers]: for each family of [families], in its order, the
     cover of [Coq_transl.declaration_cover], eligible or not with the
     reason it gives; of an eligible one, whether it is a [Prop]-sorted or
     a data family ([Coq_transl.family_cover]), and at the charging mode
     set, the number of its leaves below the root ([Spec_rules.is_root]),
     the survivors of each, the number of rules emitted and the reasons of
     the others ([Coq_transl.leaf_emission]), the reasons of the leaves not
     split for a bound ([Spec_rules.stop], all but "no demand"), and the
     fields that the survivors of the emitted leaves solve, all of them and
     those whose guard is stated uncomputed at a solution that is not a
     variable ([Spec_rules.solved_fields]); and, in both charging modes,
     conservative (1) and emitted (0), whether the leaves differ, up to the
     names of their variables, the rules emitted and their total size, and
     the leaves of the one at which a split was refused for its size or its
     clauses and the other split further.  The local facts of the
     hypotheses are instances of the same branches; their fields are not
     counted apart.
   * [local_facts]: for each hypothesis of the goal, innermost first, the
     decision of [Coq_transl.add_local_fact] ([Coq_transl.local_fact_decision])
     with the hypotheses registered as for a problem.  A decision is that
     of the hypothesis alone: a written problem leaves out a fact that
     repeats that of an earlier hypothesis
     ([without_repeated_facts] of coq_transl.ml).
   * [mutual_blocks]: the fixpoint blocks of the constants that the
     statement and the context mention directly
     ([Coq_transl.fixpoint_siblings]), with their numbers of components
     with and without a constant of their own
     ([Coq_transl.fixpoint_block_counts]); a block that only the body of
     another definition reaches is not among them, and has its line
     [mutual_block] in the decision log of a problem that holds it.
   * [spec_errors]: the items of the second set that could not be read: a
     cover in a charging mode, a block, a hypothesis whose translation
     fails or makes no decision, and the whole set, once, when it cannot be
     read at all.  Where the type of a local assumption cannot be
     converted, every hypothesis admitted to a family is one, since each
     reads the local equalities of the context; the translation of a
     problem of the goal then fails as a whole (see [spec_census]). *)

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

(* The state of the counts of a goal: its hypotheses, the declarations
   read, the constants mentioned, the counts so far, and the function that
   begins anew the translation state they are read in, after an item that
   raised. *)
type state = {
  hyp_names : string list;
  declarations : (string, declaration option) Hashtbl.t;
  mentioned : (string, unit) Hashtbl.t;
  mutable counts : counts;
  restart : unit -> unit;
}

(******************************************************************************)
(* The second set of fields *)

(* A family's cover as the census reads it in one charging mode: the
   targets of its leaves, by ordinal, with the reason each was not split
   ([stop]), and, of its leaves below the root, the survivors of each, the
   number of those whose rule is emitted, the total size of those rules,
   the reasons of the others ([Coq_transl.leaf_emission]), and the fields
   that the survivors of the emitted leaves solve, summed over the leaves
   ([Spec_rules.solved_fields]). *)
type mode_cover = {
  mc_leaves : (Spec_rules.pat list * Spec_rules.stop) list;
  mc_survivors : int list;
  mc_emitted : int;
  mc_size : int;
  mc_omitted : string list;
  mc_fields : Spec_rules.solved_fields;
}

(* The cover of an eligible family in the two charging modes,
   conservative (1) and emitted (0), and whether the family is a data
   family as the translation classifies it ([Coq_transl.family_cover]). *)
type modes = {
  md_data : bool;
  md_conservative : mode_cover;
  md_emitted : mode_cover;
}

(* A family of [families] that has a cover or the reason it has none. *)
type family = {
  fm_name : string;
  fm_cover : (modes, string) result;
}

type hypothesis = {
  hp_name : string;
  hp_decision : Coq_transl.local_fact_decision option;
}

(* A fixpoint block of a mentioned constant: the constants defined as its
   components, sorted, and its numbers of components, all of them, those
   that are constants and the others ([Coq_transl.fixpoint_block_counts]). *)
type block = {
  bk_constants : string list;
  bk_counts : int * int * int;
}

(* The second set of fields of a goal: its families, its hypotheses and its
   blocks, the charging mode its fields read the cover at, the one set, and
   the items that could not be read. *)
type spec = {
  sp_families : family list;
  sp_hypotheses : hypothesis list;
  sp_blocks : block list;
  sp_charging : int;
  sp_errors : int;
}

let spec_failed () =
  { sp_families = []; sp_hypotheses = []; sp_blocks = [];
    sp_charging = !Coq_transl_opts.opt_spec_charge_skipped; sp_errors = 1 }

let mode_cover cv =
  let open Spec_rules in
  let below =
    List.filter_map
      (fun lf ->
         if is_root lf then None
         else
           match lf.lf_visit with
           | Some v -> Some (v, Coq_transl.leaf_emission lf)
           | None -> invalid_arg "a leaf below the root with no visit")
      cv.cv_leaves
  in
  let emitted =
    List.filter_map
      (fun (v, emission) -> if emission = Ok () then Some v else None)
      below
  in
  let sum f = List.fold_left (fun n v -> n + f v) 0 emitted in
  { mc_leaves = List.map (fun lf -> (lf.lf_targets, lf.lf_stop)) cv.cv_leaves;
    mc_survivors =
      List.map (fun (v, _) -> List.length v.vs_candidate.cd_survivors) below;
    mc_emitted = List.length emitted;
    mc_size = sum (fun v -> v.vs_size);
    mc_omitted =
      List.filter_map
        (function (_, Error reason) -> Some reason | (_, Ok ()) -> None)
        below;
    mc_fields =
      { sf_solved = sum (fun v -> v.vs_candidate.cd_fields.sf_solved);
        sf_weaker = sum (fun v -> v.vs_candidate.cd_fields.sf_weaker) } }

(* Whether the leaves of the two covers are the same, up to the names of
   their variables. *)
let leaves_differ a b =
  let same (x, _) (y, _) =
    Spec_rules.instance_targets x y && Spec_rules.instance_targets y x
  in
  not (List.equal same a.mc_leaves b.mc_leaves)

(* The leaves of [a] that a split refused for its size or its clauses left
   at which [b] split further: [b] has a leaf that is a strict instance of
   the targets. *)
let refused a b =
  let open Spec_rules in
  List.length
    (List.filter
       (fun (targets, stop) ->
          (stop = Size || stop = Clauses) &&
          List.exists
            (fun (targets', _) ->
               instance_targets targets targets' &&
               not (instance_targets targets' targets))
            b.mc_leaves)
       a.mc_leaves)

let spec_switches =
  Coq_transl_opts.[opt_predicate_pattern_rules; opt_data_pattern_rules;
                   opt_local_facts]

(* [census_scope f] is [f ()] with nothing written to the decision log
   ([Coq_erasure.without_decision_log]), and then the switches
   [spec_switches] and the counts of [Hammer_spec_stats] again as they were
   before it, and the translation state cleared, whether it returns or
   raises.  [f] sets the switches for its own work, and this is their one
   restore.  Nothing is logged because a log shared with the problems of
   gen-atp would otherwise hold the decisions of translations that write no
   problem. *)
let census_scope f =
  let saved = List.map ( ! ) spec_switches in
  Fun.protect
    ~finally:(fun () ->
      List.iter2 ( := ) spec_switches saved;
      Coq_transl.cleanup ())
    (fun () ->
      Coq_erasure.without_decision_log (fun () ->
        Coq_transl.keeping_counts f))

(* [at_charging mode f] is [f ()] with the charging mode of the covers set
   to [mode], and then the mode again as it was before it, whether [f]
   returns or raises. *)
let at_charging mode f =
  let open Coq_transl_opts in
  let charging = !opt_spec_charge_skipped in
  opt_spec_charge_skipped := mode;
  Fun.protect ~finally:(fun () -> opt_spec_charge_skipped := charging) f

let critical = function
  | Sys.Break | Out_of_memory | Stack_overflow | Control.Timeout
  | Logic_monad.Tac_Timeout ->
      true
  | _ ->
      false

(* [attempt ~restart f] is [Some (f ())], or, where [f] raises an
   exception that is not [critical], [None] after [restart ()]: the item
   that raised is one error of the census, an anomaly of the translation
   included, and [restart] begins anew the state the next item starts
   from, which the error may have left half updated. *)
let attempt ~restart f =
  try Some (f ()) with
  | e when critical e -> raise e
  | _ -> restart (); None

(* The second set of fields, read with the switches [spec_switches] set,
   in the scope of [census_scope].  The covers in each charging mode and
   the local facts start each from a translation state of their own
   ([Coq_transl.begin_problem]), the blocks are read in that of the
   conservative covers, and each item after an item that raised starts
   from a state begun anew. *)
let spec_census defs hyps families mentioned =
  let errors = ref 0 in
  let guarded ~registered f =
    attempt f ~restart:(fun () ->
      incr errors;
      Coq_transl.begin_problem defs registered)
  in
  let charging = !Coq_transl_opts.opt_spec_charge_skipped in
  let covers mode =
    at_charging mode (fun () ->
      Coq_transl.begin_problem defs [];
      List.map
        (fun name ->
           guarded ~registered:[] (fun () ->
             Result.map
               (fun fc ->
                  (fc.Coq_transl.fc_data,
                   mode_cover fc.Coq_transl.fc_cover))
               (fst (Coq_transl.as_translation name (fun () ->
                  Coq_transl.declaration_cover name)))))
        families)
  in
  let blocks () =
    List.sort_uniq compare
      (List.filter_map
         (fun name ->
            Option.flatten
              (guarded ~registered:[] (fun () ->
                 match Coq_transl.fixpoint_siblings name with
                 | [] -> None
                 | siblings ->
                    Some
                      { bk_constants =
                          List.sort String.compare
                            (name :: List.filter_map Fun.id siblings);
                        bk_counts =
                          Coq_transl.fixpoint_block_counts siblings })))
         mentioned)
  in
  let census () =
    List.iter (fun switch -> switch := true) spec_switches;
    let conservative = covers 1 in
    let blocks = blocks () in
    let emitted = covers 0 in
    let families =
      List.filter_map
        (fun (name, (conservative, emitted)) ->
           Option.map
             (fun cover -> { fm_name = name; fm_cover = cover })
             (match conservative, emitted with
              | Some (Ok (data, c)), Some (Ok (_, e)) ->
                  Some
                    (Ok { md_data = data; md_conservative = c;
                          md_emitted = e })
              | Some (Error reason), _ | _, Some (Error reason) ->
                  Some (Error reason)
              | _ -> None))
        (List.combine families (List.combine conservative emitted))
    in
    Coq_transl.begin_problem defs hyps;
    (* Each hypothesis is translated on its own, with every hypothesis
       registered as for a problem.  One whose own translation raises, such
       as a local definition whose body cannot be converted, is counted in
       [spec_errors], and the others are still decided.  What every
       admitted hypothesis reads is shared: the local equalities of the
       context ([Coq_transl.add_local_fact]) are read from the types of all
       the local assumptions, so where one of those types cannot be
       converted, every hypothesis whose type is admitted to a family
       raises there and is counted, and only those refused before, such as
       one in no family, are decided.  A problem of such a goal is not
       written at all: its translation translates every hypothesis, the one
       that cannot be read included, and stops at the first error.  So a
       hypothesis counted in [spec_errors] marks a goal that has no
       problem. *)
    let hypotheses =
      List.map
        (fun name ->
           let decision =
             match
               guarded ~registered:hyps (fun () ->
                 Coq_transl.retranslate [name];
                 Coq_transl.local_fact_decision name)
             with
             | Some None -> incr errors; None
             | Some decision -> decision
             | None -> None
           in
           { hp_name = name; hp_decision = decision })
        hyps
    in
    { sp_families = families; sp_hypotheses = hypotheses; sp_blocks = blocks;
      sp_charging = charging; sp_errors = !errors }
  in
  match attempt census ~restart:(fun () -> incr errors) with
  | Some spec -> spec
  | None ->
      { (spec_failed ()) with sp_charging = charging; sp_errors = !errors }

(* An entry of a list field: its name, then each field as "|<key>=<value>". *)
let entry name fields =
  String.concat "|"
    (name :: List.map (fun (key, value) -> key ^ "=" ^ value) fields)

(* A list of values, separated by "/", "-" for none. *)
let listed = function
  | [] -> "-"
  | values -> String.concat "/" values

(* The reasons [reasons] with the number of each, "<reason>:<n>", in byte
   order. *)
let tally reasons =
  listed
    (List.map
       (fun reason ->
          reason ^ ":"
          ^ string_of_int (List.length (List.filter (( = ) reason) reasons)))
       (List.sort_uniq String.compare reasons))

let family_entry charging fm =
  entry fm.fm_name
    (match fm.fm_cover with
     | Error reason -> [("eligible", "no"); ("reason", reason)]
     | Ok md ->
         let (conservative, emitted) = (md.md_conservative, md.md_emitted) in
         let mc = if charging = 1 then conservative else emitted in
         let stops =
           List.filter_map
             (fun (_, stop) ->
                if stop = Spec_rules.No_demand then None
                else Some (Spec_rules.string_of_stop stop))
             mc.mc_leaves
         in
         [("eligible", "yes");
          ("sort", if md.md_data then "data" else "prop");
          ("leaves", string_of_int (List.length mc.mc_survivors));
          ("survivors", listed (List.map string_of_int mc.mc_survivors));
          ("emitted", string_of_int mc.mc_emitted);
          ("omitted", tally mc.mc_omitted);
          ("stops", tally stops);
          ("weaker", string_of_int mc.mc_fields.Spec_rules.sf_weaker);
          ("solved", string_of_int mc.mc_fields.Spec_rules.sf_solved);
          ("differ",
           if leaves_differ conservative emitted then "yes" else "no");
          ("emitted1", string_of_int conservative.mc_emitted);
          ("size1", string_of_int conservative.mc_size);
          ("emitted0", string_of_int emitted.mc_emitted);
          ("size0", string_of_int emitted.mc_size);
          ("refused1", string_of_int (refused conservative emitted));
          ("refused0", string_of_int (refused emitted conservative))])

let hypothesis_entry hp =
  entry hp.hp_name
    (match hp.hp_decision with
     | None -> [("record", "-")]
     | Some d ->
         [("family", Option.default "-" d.Coq_transl.hd_family);
          ("record", d.hd_record);
          ("reason", d.hd_reason);
          ("layers",
           match d.hd_fact with
           | Some (_, layers) -> string_of_int layers
           | None -> "-");
          ("equalities", listed d.hd_equalities)])

let block_entry bk =
  let (components, constants, others) = bk.bk_counts in
  entry (String.concat "/" bk.bk_constants)
    [("components", string_of_int components);
     ("with", string_of_int constants);
     ("without", string_of_int others)]

let header =
  String.concat "\t"
    ["goal"; "families"; "ctor_headed_families"; "hyp_pred"; "hyp_data";
     "hyp_pred_at_ctor"; "hyp_data_at_ctor"; "hyp_single_ctor"; "compound_params";
     "expanded_in_term_position"; "poly_pred_tyvar"; "prop_as_type_param"; "errors"]
  ^ "\t"
  ^ String.concat "\t"
      ["family_covers"; "local_facts"; "mutual_blocks"; "spec_errors"]

(* The names of a family list are inductive names, which hold no blank, TAB
   or comma. *)
let row name c spec =
  String.concat "\t"
    ([name; String.concat "," c.families; String.concat "," c.ctor_headed_families] @
     List.map string_of_int
       [c.hyp_pred; c.hyp_data; c.hyp_pred_at_ctor; c.hyp_data_at_ctor; c.hyp_single_ctor;
        c.compound_params; c.expanded_in_term_position; c.poly_pred_tyvar;
        c.prop_as_type_param; c.errors] @
     List.map (String.concat ",")
       [List.map (family_entry spec.sp_charging) spec.sp_families;
        List.map hypothesis_entry spec.sp_hypotheses;
        List.map block_entry spec.sp_blocks] @
     [string_of_int spec.sp_errors])

(******************************************************************************)
(* The counts *)

let empty = {
  families = []; ctor_headed_families = [];
  hyp_pred = 0; hyp_data = 0; hyp_pred_at_ctor = 0; hyp_data_at_ctor = 0;
  hyp_single_ctor = 0; compound_params = 0; expanded_in_term_position = 0;
  poly_pred_tyvar = 0; prop_as_type_param = 0; errors = 0;
}

let failed = { empty with errors = 1 }

let update st f = st.counts <- f st.counts

let incr_if b n = if b then n + 1 else n

(* [Some (f ())], or [None] and one more error when it raises
   ([attempt]). *)
let guarded_value st f =
  attempt f ~restart:(fun () ->
    update st (fun c -> { c with errors = c.errors + 1 });
    st.restart ())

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
  | Const name ->
      Hashtbl.replace st.mentioned name ();
      occurrence st ctx name args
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

(* The first set of fields of the goal [goal] in the context [hyps], and
   the constants that its statement and its context mention, sorted, read
   in the translation state of the declarations [defs]. *)
let count defs goal hyps =
  let st =
    { hyp_names = hyps; declarations = Hashtbl.create 64;
      mentioned = Hashtbl.create 64; counts = empty;
      restart = (fun () -> Coq_transl.begin_problem defs []) }
  in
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
  let sorted = List.sort String.compare in
  ({ c with families = sorted c.families;
            ctor_headed_families = sorted c.ctor_headed_families },
   sorted (Hashtbl.fold (fun name () acc -> name :: acc) st.mentioned []))

let census defs goal hyps =
  census_scope (fun () ->
    Coq_transl.begin_problem defs [];
    let (counts, mentioned) = count defs goal hyps in
    (counts, spec_census defs hyps counts.families mentioned))
