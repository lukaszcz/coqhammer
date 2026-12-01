(* Patterns of constructor indices, the template of a family's inverse and the
   index matcher *)

open Hammer_lib
open Coqterms

type pat =
  | PVar of string
  | PCtor of string * coqterm list * pat list
  | PStuck of coqterm

let rec term_of_pat p =
  match p with
  | PVar x -> Var x
  | PCtor (d, qs, fs) -> mk_long_app (Const d) (qs @ List.map term_of_pat fs)
  | PStuck t -> t

let rec pat_mentions y p =
  match p with
  | PVar x -> x = y
  | PCtor (_, qs, fs) ->
     List.exists (var_occurs y) qs || List.exists (pat_mentions y) fs
  | PStuck t -> var_occurs y t

(* [p] with [term] applied to its translated terms and [var] to its
   variables *)
let rec map_pat ~term ~var p =
  match p with
  | PVar x -> var x
  | PCtor (d, qs, fs) ->
     PCtor (d, List.map term qs, List.map (map_pat ~term ~var) fs)
  | PStuck t -> PStuck (term t)

let subst_pat y p =
  let tm = term_of_pat p in
  (* translated terms in patterns are first-order, so [substvar] has no
     binder to rename, and a term without [y] is left as it is rather than
     walked *)
  let term t = if var_occurs y t then substvar y tm t else t in
  map_pat ~term ~var:(fun x -> if x = y then p else PVar x)

(* whether two patterns have one term; patterns of one shape are compared
   as patterns, so that the terms are built only for a constructor against
   a stuck term *)
let rec same_pat p q =
  match p, q with
  | PVar x, PVar x' -> x = x'
  | PCtor (d, qs, fs), PCtor (d', qs', fs') ->
     d = d' && qs = qs' && List.equal same_pat fs fs'
  | PStuck t, PStuck t' -> t = t'
  | (PVar x, PStuck (Var x') | PStuck (Var x'), PVar x) -> x = x'
  | (PCtor _ as c, PStuck t | PStuck t, (PCtor _ as c)) -> term_of_pat c = t
  | _ -> false

type item =
  | Field of string * coqterm
  | Payload of coqterm

type recursive_entry = {
  re_family : string;
  re_subject : string option;
  re_same_params : bool;
  re_indices : pat list option;
}

type branch = {
  br_ctor : string;
  br_telescope : item list;
  br_indices : pat list;
  br_spine : coqterm option;
  br_recursive : recursive_entry list;
  br_computed : (string * string list) list;
}

type formal =
  | Informative of string * coqterm option
  | Proof of string * coqterm

type template = {
  tm_params : formal list;
  tm_formals : formal list;
  tm_subject : string option;
  tm_atom : coqterm;
  tm_branches : branch list;
}

let field_names br =
  List.filter_map (function Field (y, _) -> Some y | Payload _ -> None)
    br.br_telescope

(* [br] with [term] applied to its translated terms, [var] to the variables
   of its patterns and [name] to the names of its fields *)
let map_branch ~term ~var ~name br =
  let pat = map_pat ~term ~var in
  { br with
    br_telescope =
      List.map
        (function
          | Field (y, g) -> Field (name y, term g)
          | Payload prop -> Payload (term prop))
        br.br_telescope;
    br_indices = List.map pat br.br_indices;
    br_spine = Option.map term br.br_spine;
    br_recursive =
      List.map
        (fun entry ->
           { entry with
             re_subject = Option.map name entry.re_subject;
             re_indices = Option.map (List.map pat) entry.re_indices })
        br.br_recursive;
    br_computed =
      List.map (fun (y, ys) -> (name y, List.map name ys)) br.br_computed }

let refresh_template tm =
  let fields = List.concat_map field_names tm.tm_branches in
  let formal_name = function Informative (x, _) | Proof (x, _) -> x in
  let names =
    List.map formal_name (tm.tm_params @ tm.tm_formals)
    @ (match tm.tm_subject with Some x -> [x] | None -> []) @ fields
  in
  let renaming = List.map (fun x -> (x, refresh_varname x)) names in
  let rename x =
    match List.assoc_opt x renaming with Some y -> y | None -> x
  in
  let subst =
    dsubst (List.map (fun (x, y) -> (x, lazy (Var y))) renaming)
  in
  let subst_formals =
    List.map (function
      | Informative (x, g) -> Informative (rename x, Option.map subst g)
      | Proof (x, prop) -> Proof (rename x, subst prop))
  in
  { tm_params = subst_formals tm.tm_params;
    tm_formals = subst_formals tm.tm_formals;
    tm_subject = Option.map rename tm.tm_subject;
    tm_atom = subst tm.tm_atom;
    tm_branches =
      List.map
        (map_branch ~term:subst ~var:(fun x -> PVar (rename x)) ~name:rename)
        tm.tm_branches }

let branch_at_targets tm ~targets br =
  let formals =
    List.filter_map (function Informative (x, _) -> Some x | Proof _ -> None)
      tm.tm_formals
  in
  let reject what =
    raise (Hammer_errors.HammerError
             ("internal translation error: " ^ what ^ " of " ^ br.br_ctor))
  in
  if List.compare_lengths targets formals <> 0 then
    reject
      (string_of_int (List.length targets) ^ " targets for the "
       ^ string_of_int (List.length formals) ^ " index formals");
  List.iter
    (fun y ->
       if List.exists (pat_mentions y) targets then
         reject ("a target that mentions the field " ^ y))
    (field_names br);
  let solutions = List.combine formals targets in
  let terms = List.map (fun (x, p) -> (x, lazy (term_of_pat p))) solutions in
  let term t =
    if List.exists (fun (x, _) -> var_occurs x t) solutions then
      dsubst terms t
    else
      t
  in
  let var x =
    match List.assoc_opt x solutions with Some p -> p | None -> PVar x
  in
  map_branch ~term ~var ~name:Fun.id br

let rec string_of_pat p =
  match p with
  | PVar x -> "PVar " ^ x
  | PCtor (d, qs, fs) ->
     "PCtor(" ^ d ^ "; " ^ String.concat ", " (List.map string_of_coqterm qs)
     ^ "; " ^ String.concat ", " (List.map string_of_pat fs) ^ ")"
  | PStuck t -> "PStuck(" ^ string_of_coqterm t ^ ")"

type outcome =
  | Clash
  | Match of (string * pat) list * (pat * pat) list

type used = { local_eqs : string list; dependent_injectivity : bool }

let match_indices ~dependent_ctor ~ctor_inductive ~local_eqs ~targets br =
  let fields = field_names br in
  let field_in p = List.find_opt (fun y -> pat_mentions y p) fields in
  let check_fresh where p =
    match field_in p with
    | Some y ->
       raise (Hammer_errors.HammerError
                ("internal translation error: the field " ^ y ^ " of "
                 ^ br.br_ctor ^ " occurs in " ^ where))
    | None -> ()
  in
  if List.compare_lengths targets br.br_indices <> 0 then
    raise (Hammer_errors.HammerError
             ("internal translation error: "
              ^ string_of_int (List.length targets) ^ " targets for the "
              ^ string_of_int (List.length br.br_indices) ^ " indices of "
              ^ br.br_ctor));
  List.iter (check_fresh "a target") targets;
  List.iter
    begin fun (e, l, r) ->
      check_fresh ("the local equality " ^ e) l;
      check_fresh ("the local equality " ^ e) r
    end
    local_eqs;
  let eqs =
    List.map (fun (e, l, r) -> (e, l, term_of_pat l, r, term_of_pat r))
      local_eqs
  in
  (* each side of a local equality whose other side is a constructor, by its
     term, with the equality's name and that constructor, in the order of
     [local_eqs] *)
  let ctor_sides =
    List.concat_map
      begin fun (e, l, lt, r, rt) ->
        (match r with PCtor _ -> [(lt, (e, r))] | _ -> [])
        @ (match l with PCtor _ -> [(rt, (e, l))] | _ -> [])
      end
      eqs
  in
  (* the stuck terms in the constructor that the first equality of
     [ctor_sides] for the stuck term [t] gives it *)
  let successors t =
    let rec stuck acc p =
      match p with
      | PStuck s -> s :: acc
      | PCtor (_, _, fs) -> List.fold_left stuck acc fs
      | PVar _ -> acc
    in
    match List.assoc_opt t ctor_sides with
    | Some (_, u) -> stuck [] u
    | None -> []
  in
  (* whether replacing [t] can lead back to [t] *)
  let cyclic t =
    let rec search seen pending =
      match pending with
      | [] -> false
      | s :: pending' when List.mem s seen -> search seen pending'
      | s :: pending' -> s = t || search (s :: seen) (successors s @ pending')
    in
    search [] (successors t)
  in
  (* the replacements of stuck terms by constructors: those of [ctor_sides]
     that cannot lead back to the term they replace *)
  let replacements =
    List.filter (fun (t, _) -> not (cyclic t)) ctor_sides
  in
  let consulted = ref [] in
  let dependent = ref false in
  let clash = ref false in
  let consult e =
    if not (List.mem e !consulted) then consulted := e :: !consulted
  in
  (* the name of a local equality whose two sides are [a] and [b] *)
  let equality_between a b =
    List.find_map
      begin fun (e, _, l, _, r) ->
        if (l = a && r = b) || (l = b && r = a) then Some e else None
      end
      eqs
  in
  (* the local equalities that identify the target's parameters with the
     pattern's, pair by pair, if every pair is equal or identified *)
  let rec identify acc qs1 qs2 =
    match qs1, qs2 with
    | [], [] -> Some (List.rev acc)
    | q1 :: qs1', q2 :: qs2' when q1 = q2 -> identify acc qs1' qs2'
    | q1 :: qs1', q2 :: qs2' ->
       begin match equality_between q1 q2 with
       | Some e -> identify (e :: acc) qs1' qs2'
       | None -> None
       end
    | _ -> None
  in
  (* [pairs] are the (target, pattern) pairs still to compare, left to right;
     [solved] and [residual] are in reverse order.

     No target side holds a field: the targets and the local equalities hold
     none, a solution is substituted away from every pattern side, and the
     sides of a pair are exchanged only when its pattern side holds none.
     So a field met as [PVar] is unsolved, and a solution holds no field.

     Termination.  A pair met again is dropped, and the sides of the pairs
     met are drawn from a finite set of sub-patterns, as the interface
     counts them; so finitely many pairs are compared, each pushes
     finitely many, and the walk ends.

     Each step on a pair deletes it, solves a field, clashes, keeps a
     residual, steps into the fields of two constructors, exchanges the
     sides, or replaces a stuck term by a constructor; after an exchange
     comes a replacement or a residual, and after a replacement no other one
     at that pair.  The unfolding of a pattern replaces each stuck term that
     has a replacement by its constructor, recursively; it is finite, since
     no replacement leads back to the term it replaces.  So the total size
     of the two unfolded sides is a measure that an exchange and a
     replacement keep and a decomposition strictly shrinks.

     A pair met again has finished its comparison, so dropping it removes
     only duplicates.  The pairs that a pair pushes, directly or through
     others, hold only fields that it holds: the targets and the local
     equalities hold none, and a solution removes a field.  While some of
     them are left, the walk takes only them until a solution, so the first
     solution in that time solves a field of the pair, and no pair met after
     it holds that field.  Before a solution, the pairs that it pushes ahead
     of a decomposition, an exchange and a replacement, differ from it in
     the shape of a side, and those after one have a smaller measure; so
     none is the pair itself.  A finished pair met again holds no solved
     field, so its comparison solved none, and no solution has changed its
     residuals, which hold only its fields.  The rules read nothing but the
     pair and the inputs: its clash is flagged, its equalities recorded, its
     use of dependent injectivity marked and its residuals kept, and
     comparing it again would repeat just these.  Without the rule on
     cycles there would be no measure, and a pair could be met again inside
     its own comparison.

     The pairs compared are keyed structurally: their terms are first-order,
     so structural equality is their identity, and [Hashtbl.hash] reads a
     bounded prefix of a pair, which only makes pairs that differ deeper
     share a bucket.  A step walks its pair for the identity test, once per
     pair compared in its bucket, once per field to search for it and once
     per local equality to look up a replacement; a solution walks the pairs
     and residuals it is substituted in. *)
  let compared = Hashtbl.create 64 in
  let rec walk solved residual pairs =
    match pairs with
    | [] -> (List.rev solved, List.rev residual)
    | pair :: rest when Hashtbl.mem compared pair -> walk solved residual rest
    | ((t, p) as pair) :: rest ->
       Hashtbl.add compared pair ();
       let keep () = walk solved (pair :: residual) rest in
       if same_pat t p then
         walk solved residual rest
       else
         match t, p with
         | _, PVar y when List.mem y fields ->
            let subst = subst_pat y t in
            let apply (t', p') = (t', subst p') in
            let (changed, kept) =
              List.partition (fun (_, p') -> pat_mentions y p') residual
            in
            walk ((y, t) :: solved) kept
              (List.rev_map apply changed @ List.map apply rest)
         | PCtor (d1, qs1, fs1), PCtor (d2, qs2, fs2)
           when ctor_inductive d1 = ctor_inductive d2 ->
            if d1 <> d2 then
              begin
                (* the walk goes on, so that the equalities it consults do
                   not depend on which clash comes first *)
                clash := true;
                walk solved residual rest
              end
            else
              begin match identify [] qs1 qs2 with
              | Some es when List.compare_lengths fs1 fs2 = 0 ->
                 List.iter consult es;
                 if dependent_ctor d2 then dependent := true;
                 walk solved residual (List.combine fs1 fs2 @ rest)
              | _ -> keep ()
              end
         | PStuck tm, PCtor _ ->
            begin match List.assoc_opt tm replacements with
            | Some (e, u) ->
               consult e;
               walk solved residual ((u, p) :: rest)
            | None -> keep ()
            end
         | PCtor _, (PVar _ | PStuck _) when field_in p = None ->
            walk solved residual ((p, t) :: rest)
         | _ -> keep ()
  in
  let (solved, residual) =
    walk [] [] (List.combine targets br.br_indices)
  in
  ((if !clash then Clash else Match (solved, residual)),
   { local_eqs = List.rev !consulted; dependent_injectivity = !dependent })

type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
}

let is_identity t =
  match t with
  | Equal (a, b) -> a = b
  | _ -> false

let alternative ~subject br solved residual =
  let reject what =
    raise (Hammer_errors.HammerError
             ("internal translation error: " ^ what ^ " of " ^ br.br_ctor))
  in
  List.iter
    (fun (y, p) ->
       List.iter
         (function
           | Field (f, _) when pat_mentions f p ->
              reject ("the solution of " ^ y ^ " mentions the field " ^ f)
           | Field _ | Payload _ -> ())
         br.br_telescope;
       if List.exists (fun (t, q) -> pat_mentions y t || pat_mentions y q)
            residual
       then
         reject ("a residual mentions the solved field " ^ y))
    solved;
  let solutions = List.map (fun (y, p) -> (y, lazy (term_of_pat p))) solved in
  let substitute t =
    if List.exists (fun (y, _) -> var_occurs y t) solved then
      dsubst solutions t
    else
      t
  in
  let conjunct t =
    let t' = substitute t in
    if is_identity t' && not (is_identity t) then [] else [Conjunct t']
  in
  let links =
    List.concat_map
      (function
        | Field (y, guard) ->
           (if List.mem_assoc y solved then [] else [Witness y])
           @ conjunct guard
        | Payload prop -> conjunct prop)
      br.br_telescope
  in
  let residuals =
    List.filter (fun eq -> not (is_identity eq))
      (List.rev_map (fun (t, p) -> mk_eq (term_of_pat t) (term_of_pat p))
         residual)
  in
  let subject =
    match subject, br.br_spine with
    | Some x, Some spine -> [mk_eq (Var x) (substitute spine)]
    | _, None -> []
    | None, Some _ ->
       raise (Hammer_errors.HammerError
                ("internal translation error: no subject of " ^ br.br_ctor))
  in
  { alt_links = links; alt_equations = residuals @ subject }

let formula_of_alternative alt =
  List.fold_right
    (fun link body ->
       match link with
       | Witness y -> mk_exists y type_any body
       | Conjunct c -> mk_and c body)
    alt.alt_links
    (match alt.alt_equations with
     | [] -> Const "$True"
     | equations -> join_right mk_and equations)

let conjuncts alt =
  List.filter_map (function Conjunct c -> Some c | Witness _ -> None)
    alt.alt_links
  @ alt.alt_equations

let shared_conjuncts alternatives =
  let escapes alt c =
    List.exists
      (function Witness y -> var_occurs y c | Conjunct _ -> false)
      alt.alt_links
  in
  match alternatives with
  | first :: _ :: _ ->
     List.fold_left
       (fun shared c ->
          if List.mem c shared ||
               List.exists
                 (fun alt -> escapes alt c || not (List.mem c (conjuncts alt)))
                 alternatives
          then shared
          else shared @ [c])
       [] (conjuncts first)
  | _ -> []

let rule ~outer ~atom ~hoist alternatives =
  let hoisted = if hoist then shared_conjuncts alternatives else [] in
  let remaining alt =
    { alt_links =
        List.filter
          (function Conjunct c -> not (List.mem c hoisted) | Witness _ -> true)
          alt.alt_links;
      alt_equations =
        List.filter (fun c -> not (List.mem c hoisted)) alt.alt_equations }
  in
  match alternatives with
  | [] -> outer (mk_not atom)
  | _ ->
     outer
       (mk_impl atom
          (List.fold_right mk_and hoisted
             (join_right mk_or
                (List.map
                   (fun alt -> formula_of_alternative (remaining alt))
                   alternatives))))

let weaker_guards br solved =
  List.filter_map
    (fun (y, ys) ->
       if List.exists (fun z -> List.mem_assoc z solved) ys then Some y
       else None)
    br.br_computed

let size = term_size

type polarity = Positive | Negative

let clause_estimate_cap = max_int / 4

(* Counts from one to the cap: a sum of two is below [max_int], and a
   product is computed only once it is known not to exceed the cap. *)
let saturating_add a b = min clause_estimate_cap (a + b)

let saturating_mul a b =
  if a > clause_estimate_cap / b then clause_estimate_cap else a * b

let conjoin (c, l) (d, m) = (saturating_add c d, saturating_add l m)

let disjoin (c, l) (d, m) =
  (saturating_mul c d,
   saturating_add (saturating_mul d l) (saturating_mul c m))

exception Not_estimable

let clause_estimate polarity fm =
  let literal = (1, 1) in
  (* the estimates of [fm] asserted and denied *)
  let rec both fm =
    match fm with
    | Quant (_, (_, _, body)) -> both body
    | App (Const "~", a) ->
       let (pa, na) = both a in
       (na, pa)
    | App (App (Const ("&" | "|" | "=>" | "<=>" as c), a), b) ->
       let (pa, na) = both a in
       let (pb, nb) = both b in
       begin match c with
       | "&" -> (conjoin pa pb, disjoin na nb)
       | "|" -> (disjoin pa pb, conjoin na nb)
       | "=>" -> (disjoin na pb, conjoin pa nb)
       | _ ->
          (conjoin (disjoin na pb) (disjoin nb pa),
           conjoin (disjoin pa pb) (disjoin na nb))
       end
    | Equal _ -> (literal, literal)
    | Var _ | Const _ | App _ ->
       begin match fst (flatten_app fm) with
       | Var _ -> (literal, literal)
       | Const c when not (is_logop c) -> (literal, literal)
       | _ -> raise Not_estimable
       end
    | _ -> raise Not_estimable
  in
  match both fm with
  | (asserted, denied) ->
     Some (match polarity with Positive -> asserted | Negative -> denied)
  | exception Not_estimable -> None
