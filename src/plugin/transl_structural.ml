(* The axioms that a declaration states of its symbol whatever its body is:
   the typing of a constant, and the injectivity and the discrimination of
   constructors. *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Transl_state
open Transl_terms

let add_typing_axiom name ty =
  debug 2 (fun () -> print_endline ("add_typing_axiom: " ^ name));
  if not (is_logop name) && name <> "$True" && name <> "$False" && ty <> type_any then
    begin
      let axname = Atp_names.typeof_name name in
      let applied_form () =
        type_to_guard [] (refresh_bvars ty) (Const(name))
      in
      (* The typing axioms of [name] at [ty]; [erasable] says that [ty] has
         erasable content.  A product under type lifting has the membership
         of [name] in its lifted type, which lets a premise over functions
         be instantiated at [name], and the applied form, which spares the
         step through the unfolding axiom; with erasable content it has
         both, otherwise the applied form only with a target that is not a
         proposition.  An applied form that concludes only its antecedents
         is not emitted.  Any other type has its applied form if it has
         erasable content, else its membership. *)
      let add_typing_axioms erasable =
        match ty with
        | Prod(_) when opt_type_lifting &&
                       (erasable ||
                        (!opt_applied_typing &&
                         not (Coq_typing.check_type_target_is_prop ty))) ->
           applied_form () >>= fun applied ->
           make_guard [] (refresh_bvars ty) (Const(name)) >>= fun memb ->
           if !opt_applied_typing then
             add_axiom (mk_axiom axname memb) >>
             if concludes_its_antecedents applied then
               return ()
             else
               add_axiom (mk_axiom (Atp_names.suffixed axname "applied") applied)
           else
             add_axiom (mk_axiom axname (mk_and memb applied))
        | _ ->
           begin
             if erasable then applied_form ()
             else make_guard [] ty (Const(name))
           end >>= fun guard ->
           add_axiom (mk_axiom axname guard)
      in
      if opt_dependent_types &&
         Coq_erasure.has_erasable_content [] ty
      then
        (* When the type contains erasure-relevant refinements/enums, the
           applied form is built directly through type_to_guard.  This
           bypasses type lifting/optimization so that the guards of the
           applications are stated at their instances.  Every function into an enum or a refinement lands
           here, [elt -> bool] being the common case. *)
        add_typing_axioms true
      else if opt_omit_prop_typing_axioms && Coq_typing.check_type_target_is_prop ty then
        return ()
      else if opt_type_optimization &&
          (Coq_typing.check_type_target_is_type ty || Coq_typing.check_type_target_is_prop ty) then
        begin
          let fix_ax ax =
            let xvar = refresh_varname "X"
            in
            let rec hlp tm =
              match tm with
              | Quant("!", (vname, _, body)) ->
                Quant("!", (vname, type_any, hlp body))
              | App(App(Const("=>"), x), y) ->
                App(App(Const("=>"), x), hlp y)
              | Equal(x, y) ->
                if opt_hastype then
                  mk_equiv
                    (App(App(Const "$HasType", x), Var(xvar)))
                    (App(App(Const "$HasType", y), Var(xvar)))
                else
                  mk_equiv (App(x, Var(xvar))) (App(y, Var(xvar)))
              | _ -> failwith "add_typing_axiom: fix_ax"
            in
            mk_forall xvar type_any (hlp ax)
          in
          let name2 = Atp_names.type_name (name ^ "_" ^ unique_id ())
          and args = Coq_typing.get_type_args ty
          in
          (* TODO: fix proof arguments in ax *)
          let ys = mk_vars args
          in
          let ax =
            mk_long_forall args
              (mk_eq
                 (mk_long_app (Const(name2)) ys)
                 (mk_long_app (Const(name)) ys))
          in
          make_guard [] ty (Const(name2)) >>= fun guard ->
          add_axiom (mk_axiom (Atp_names.tydef_name name2) (fix_ax ax)) >>
          add_axiom (mk_axiom (Atp_names.typeof_name name) guard)
        end
      else
        add_typing_axioms false
    end
  else
    return ()

(* A declaration that erases to its carrier at every occurrence has no
   constructor symbol left for the declaration-level structural axioms to
   describe: injectivity of the erased constructor degenerates to a tautology,
   and inversion asserts a constructor shape the occurrence-level expansion
   never produces.  Only declaration-independent classifications qualify --
   [is_subset_decl] rejects parameter-dependent declarations, whose structural
   axioms are therefore kept. *)
let skip_refinement_decl_axioms indname =
  opt_dependent_types && Coq_erasure.is_subset_decl indname

let add_injection_axioms params_num constr =
  debug 2 (fun () -> print_endline ("add_injection_axioms: " ^ constr));
  let ty = coqdef_type (Defhash.find constr)
  in
  (* Status quo structural axiom: constructor injectivity is pre-existing.  For
     proof fields, proof irrelevance permits replacing the old generated
     $Proof = $Proof conjuncts by a neutral tautology; the consistency canaries
     are intentionally ATP-level tests, and preserving this harmless clutter
     keeps their search profile stable while removing the misleading proof
     equality from generated axioms. *)
  let proof_irrel_marker =
    mk_eq (Const("Hammer.ProofIrrel")) (Const("Hammer.ProofIrrel"))
  in
  let add_arg_eq is_param ctx ty name1 name2 conjs =
    if is_param then
      (* Constructor parameters are fixed by a homogeneous CIC equality; they
         are not injective payloads.  More importantly, a parameter-dependent
         declaration may collapse some constructor instances to their carrier,
         so inferring parameter equality from the erased FOL premise would be
         unsound. *)
      conjs
    else if Coq_typing.check_prop ctx ty then
      proof_irrel_marker :: conjs
    else
      (mk_eq (Var(name1)) (Var(name2))) :: conjs
  in
  let conjoin = function
    | [] -> Const("$True")
    | conjs -> join_left mk_and conjs
  in
  let rec hlp arg_index ctx ty1 ty2 args1 args2 conjs =
    match ty1, ty2 with
    | Prod(name1, lty1, value1), Prod(name2, lty2, value2) ->
      let lname1 = refresh_varname name1
      and lname2 = refresh_varname name2
      in
      let lvalue1 = simple_subst name1 (Var(lname1)) value1
      and lvalue2 = simple_subst name2 (Var(lname2)) value2
      in
      let conjs2 =
        add_arg_eq (arg_index < params_num) ctx lty1 lname1 lname2 conjs
      in
      mk_forall lname1 lty1
        (mk_forall lname2 lty2
           (hlp (arg_index + 1) ((lname1, lty1) :: (lname2, lty2) :: ctx)
              lvalue1 lvalue2 (Var(lname1) :: args1) (Var(lname2) :: args2) conjs2))
    | _ ->
      mk_impl
        (mk_eq (mk_long_app (Const(constr)) (List.rev args1))
           (mk_long_app (Const(constr)) (List.rev args2)))
        (conjoin conjs)
  in
  let rec hlp2 arg_index ctx ty1 ty2 args1 args2 conjs =
    match ty1, ty2 with
    | Prod(name1, lty1, value1), Prod(name2, lty2, value2) ->
      let lname1 = refresh_varname name1
      and lname2 = refresh_varname name2
      in
      let lvalue1 = simple_subst name1 (Var(lname1)) value1
      and lvalue2 = simple_subst name2 (Var(lname2)) value2
      in
      let conjs2 =
        add_arg_eq (arg_index < params_num) ctx lty1 lname1 lname2 conjs
      in
      (hlp2 (arg_index + 1) ((lname1, lty1) :: (lname2, lty2) :: ctx)
         lvalue1 lvalue2 (Var(lname1) :: args1) (Var(lname2) :: args2) conjs2)
      >>= fun r ->
      return (mk_forall lname1 type_any (mk_forall lname2 type_any r))
    | _ ->
      prop_to_formula ctx
        (mk_impl
           (mk_eq (mk_long_app (Const(constr)) (List.rev args1))
              (mk_long_app (Const(constr)) (List.rev args2)))
           (conjoin conjs))
  in
  match ty with
  | Prod(_) ->
     begin
       if !opt_closure_guards || opt_injectivity_guards then
         prop_to_formula [] (hlp 0 [] ty ty [] [] [])
       else
         hlp2 0 [] ty ty [] [] []
     end >>= fun ax ->
     add_axiom (mk_axiom (Atp_names.inj_name constr) ax)
  | _ ->
     return ()

let add_constructor_discrimination indname num_constructors available =
  let count = List.length available in
  if count < 2 then
    return ()
  else
    let constructors =
      List.map
        (fun (ordinal, name) ->
           let vars = Coq_typing.get_type_args (coqdef_type (Defhash.find name)) in
           (ordinal, name, vars, mk_long_app (Const name) (mk_vars vars)))
        available
    in
    let quantify convert_body vars body =
      if !opt_closure_guards || opt_discrimination_guards then
        let rec guarded ctx = function
          | Quant("!", binder) -> convert_quant ctx "!" binder guarded
          | tm -> convert_body ctx tm
        in
        guarded [] (mk_long_forall vars body)
      else
        make_fol_forall ~convert_body [] vars body
    in
    (* Each pair needs one literal. Alternatively, one unary predicate per
       bit of the kernel ordinal separates the constructor images. A model
       of the pairwise disequalities can interpret each bit as the union of
       the guarded images whose ordinal has that bit set. *)
    let rec bit_width n = if n = 0 then 0 else 1 + bit_width (n lsr 1) in
    let width = bit_width (num_constructors - 1) in
    if count <= 2 * width + 1 then
      iterM
        (fun ((_, c1, vars1, term1), (_, c2, vars2, term2)) ->
           quantify prop_to_formula (vars1 @ vars2) (mk_not (mk_eq term1 term2))
           >>= fun ax ->
           add_axiom (mk_axiom (Atp_names.discrim_name c1 c2) ax))
        (Hhlib.mk_pairs constructors)
    else
      let bits =
        List.init width
          (fun bit -> Const (Atp_names.ctor_bit_name indname (string_of_int bit)))
      in
      iterM
        (fun (ordinal, name, vars, term) ->
           let code ctx term =
             convert_term ctx term >>= fun term ->
             let literals =
               List.mapi
                 (fun bit pred ->
                    let atom = App(pred, term) in
                    if ordinal land (1 lsl bit) = 0 then mk_not atom else atom)
                 bits
             in
             return (join_left mk_and literals)
           in
           quantify code vars term >>= fun ax ->
           add_axiom (mk_axiom (Atp_names.ctor_code_name indname name) ax))
        constructors
