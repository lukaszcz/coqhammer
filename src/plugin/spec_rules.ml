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

let formal_name = function Informative (x, _) | Proof (x, _) -> x

let refresh_template tm =
  let fields = List.concat_map field_names tm.tm_branches in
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

let internal_error what =
  raise (Hammer_errors.HammerError ("internal translation error: " ^ what))

(* The substitution that puts [tm] at the parameters [params], one name per
   parameter formal, and at [targets], one per informative index formal, on
   terms and on the variables of patterns, after both counts are checked;
   [what] names the piece it is for in an error.  A parameter put at its own
   name is no part of it. *)
let instance_substitution tm ~params ~targets what =
  let count things formals kind =
    if List.compare_lengths things formals <> 0 then
      internal_error
        (string_of_int (List.length things) ^ " " ^ kind ^ " for the "
         ^ string_of_int (List.length formals) ^ " formals of " ^ what)
  in
  let param_formals = List.map formal_name tm.tm_params in
  let formals =
    List.filter_map (function Informative (x, _) -> Some x | Proof _ -> None)
      tm.tm_formals
  in
  count params param_formals "parameters";
  count targets formals "targets";
  let solutions =
    List.filter
      (fun (x, p) -> p <> PVar x)
      (List.combine param_formals (List.map (fun p -> PVar p) params)
       @ List.combine formals targets)
  in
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
  (term, var)

(* The branch [br] under the substitution [(term, var)] of
   [instance_substitution], after the check that no field of [br] occurs in
   [targets] or is one of the names [names]. *)
let branch_at (term, var) ~names ~targets br =
  List.iter
    (fun y ->
       if List.exists (pat_mentions y) targets then
         internal_error
           ("a target that mentions the field " ^ y ^ " of " ^ br.br_ctor);
       if List.mem y names then
         internal_error
           ("the field " ^ y ^ " of " ^ br.br_ctor ^ " among the variables \
             of the instance"))
    (field_names br);
  map_branch ~term ~var ~name:Fun.id br

let branch_at_targets tm ~targets br =
  let params = List.map formal_name tm.tm_params in
  branch_at
    (instance_substitution tm ~params ~targets br.br_ctor)
    ~names:[] ~targets br

let template_at_targets tm ~params ~variables ~targets =
  let (term, _) as substitution =
    instance_substitution tm ~params ~targets "a template"
  in
  let formal name = function
    | Informative (_, g) -> Informative (name, Option.map term g)
    | Proof (_, prop) -> Proof (name, term prop)
  in
  { tm with
    tm_params = List.map2 (fun f p -> formal p f) tm.tm_params params;
    tm_formals =
      variables
      @ List.filter_map
          (function
            | Proof (x, _) as f -> Some (formal x f)
            | Informative _ -> None)
          tm.tm_formals;
    tm_atom = term tm.tm_atom;
    tm_branches =
      List.map
        (branch_at substitution
           ~names:(params @ List.map formal_name variables) ~targets)
        tm.tm_branches }

let rec string_of_pat p =
  match p with
  | PVar x -> "PVar " ^ x
  | PCtor (d, qs, fs) ->
     "PCtor(" ^ d ^ "; " ^ String.concat ", " (List.map string_of_coqterm qs)
     ^ "; " ^ String.concat ", " (List.map string_of_pat fs) ^ ")"
  | PStuck t -> "PStuck(" ^ string_of_coqterm t ^ ")"

let clause_estimate_cap = max_int / 4

(* Counts from zero to the cap: a sum of two is below [max_int], and a
   product is computed only once it is known not to exceed the cap. *)
let saturating_add a b = min clause_estimate_cap (a + b)

let saturating_mul a b =
  if b = 0 then 0
  else if a > clause_estimate_cap / b then clause_estimate_cap
  else a * b

let sum f xs = List.fold_left (fun n x -> n + f x) 0 xs

(* A reading of patterns: what a variable is, what a constructor is from its
   parameters and the readings of its fields, and what a stuck term is. *)
type 'a reading = {
  rd_var : string -> 'a;
  rd_ctor : string -> coqterm list -> 'a list -> 'a;
  rd_stuck : coqterm -> 'a;
}

let rec read_pat rd p =
  match p with
  | PVar x -> rd.rd_var x
  | PCtor (d, qs, fs) -> rd.rd_ctor d qs (List.map (read_pat rd) fs)
  | PStuck t -> rd.rd_stuck t

(* The nodes of a pattern, those of a stuck term [t] counted by [stuck t],
   the rest as the term it stands for, saturating. *)
let sizes ~stuck = {
  rd_var = (fun _ -> 1);
  rd_ctor =
    (fun _ qs ns ->
       List.fold_left saturating_add (saturating_add 1 (sum term_size qs)) ns);
  rd_stuck = stuck;
}

(* A pattern as it is. *)
let patterns = {
  rd_var = (fun x -> PVar x);
  rd_ctor = (fun d qs fs -> PCtor (d, qs, fs));
  rd_stuck = (fun t -> PStuck t);
}

let pat_size = read_pat (sizes ~stuck:term_size)

type local_equality = { le_name : string; le_sides : pat * pat }

type local_equalities = {
  (* the replacement of each stuck term that has one, by its term, with
     the equality that gives it *)
  eqs_replacements : (coqterm, local_equality * pat) Hashtbl.t;
  (* the first equality whose sides are the two terms, by the pair, in
     both orientations *)
  eqs_identifications : (coqterm * coqterm, local_equality) Hashtbl.t;
  (* the unfolded size of each stuck term that has a replacement *)
  eqs_unfolded : (coqterm, int) Hashtbl.t;
  (* the unfolded pattern of each stuck term that has a replacement, where
     it was asked for *)
  eqs_unfolded_patterns : (coqterm, pat) Hashtbl.t;
}

let no_local_equalities = {
  eqs_replacements = Hashtbl.create 1;
  eqs_identifications = Hashtbl.create 1;
  eqs_unfolded = Hashtbl.create 1;
  eqs_unfolded_patterns = Hashtbl.create 1;
}

(* [p] read with [rd] at its unfolding by [replacements]: a stuck term that
   is a pattern itself and has a replacement is read as its replacement,
   recursively, each such term read once and its reading kept in [memo];
   any other stuck term is read by [rd], and a stuck term inside a
   translated term is not touched. *)
let read_unfolded replacements memo rd p =
  let rec stuck t =
    match Hashtbl.find_opt replacements t with
    | None -> rd.rd_stuck t
    | Some (_, u) ->
       match Hashtbl.find_opt memo t with
       | Some v -> v
       | None ->
          let v = read_pat { rd with rd_stuck = stuck } u in
          Hashtbl.add memo t v;
          v
  in
  read_pat { rd with rd_stuck = stuck } p

(* The stuck terms of [p] that are patterns themselves, not inside a
   translated term, prepended to [acc]. *)
let rec stuck_terms acc p =
  match p with
  | PStuck s -> s :: acc
  | PCtor (_, _, fs) -> List.fold_left stuck_terms acc fs
  | PVar _ -> acc

let prepare_local_equalities eqs =
  let add_first table key value =
    if not (Hashtbl.mem table key) then Hashtbl.add table key value
  in
  let count = 2 * List.length eqs + 1 in
  (* each side of an equality whose other side is a constructor, by its
     term, with the first such equality and that constructor *)
  let ctor_sides = Hashtbl.create count in
  let identifications = Hashtbl.create count in
  List.iter
    begin fun (le_name, l, r) ->
      let eq = { le_name; le_sides = (l, r) } in
      let lt = term_of_pat l and rt = term_of_pat r in
      (match r with PCtor _ -> add_first ctor_sides lt (eq, r) | _ -> ());
      (match l with PCtor _ -> add_first ctor_sides rt (eq, l) | _ -> ());
      add_first identifications (lt, rt) eq;
      add_first identifications (rt, lt) eq
    end
    eqs;
  let successors t =
    match Hashtbl.find_opt ctor_sides t with
    | Some (_, u) -> stuck_terms [] u
    | None -> []
  in
  (* whether replacing [t] can lead back to [t]: a search that visits each
     stuck term reachable from [t] once *)
  let cyclic t =
    let seen = Hashtbl.create 16 in
    let rec search pending =
      match pending with
      | [] -> false
      | s :: pending' when Hashtbl.mem seen s -> search pending'
      | s :: pending' ->
         s = t
         || begin
              Hashtbl.add seen s ();
              search (List.rev_append (successors s) pending')
            end
    in
    search (successors t)
  in
  let replacements = Hashtbl.create (Hashtbl.length ctor_sides) in
  Hashtbl.iter
    (fun t side -> if not (cyclic t) then Hashtbl.add replacements t side)
    ctor_sides;
  (* no replacement leads back to the term it replaces, so the unfolding
     ends; each stuck term is unfolded once *)
  let unfolded = Hashtbl.create (Hashtbl.length replacements) in
  Hashtbl.iter
    (fun t _ ->
       ignore
         (read_unfolded replacements unfolded (sizes ~stuck:term_size)
            (PStuck t)))
    replacements;
  { eqs_replacements = replacements;
    eqs_identifications = identifications;
    eqs_unfolded = unfolded;
    eqs_unfolded_patterns = Hashtbl.create (Hashtbl.length replacements) }

let unfolded_size eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded
    (sizes ~stuck:term_size) p

let unfolded_pattern eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded_patterns patterns p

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
  (* the name of the local equality [eq], consulted, after the check that
     no field occurs in its sides *)
  let checked eq =
    let (l, r) = eq.le_sides in
    check_fresh ("the local equality " ^ eq.le_name) l;
    check_fresh ("the local equality " ^ eq.le_name) r;
    eq.le_name
  in
  let consulted = ref [] in
  let dependent = ref false in
  let clash = ref false in
  let consult e =
    if not (List.mem e !consulted) then consulted := e :: !consulted
  in
  (* the name of the first local equality whose two sides are [a] and [b] *)
  let equality_between a b =
    Option.map checked
      (Hashtbl.find_opt local_eqs.eqs_identifications (a, b))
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
     pair compared in its bucket, and once per field to search for it; a
     replacement and an identification of parameters look up a term or a
     pair of terms in a table of the prepared equalities, whatever their
     number, and walk the sides of the equality they find once per field; a
     solution walks the pairs and residuals it is substituted in. *)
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
            begin match Hashtbl.find_opt local_eqs.eqs_replacements tm with
            | Some (eq, u) ->
               consult (checked eq);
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

let consulted_equalities used =
  Hhlib.sort_uniq String.compare (List.concat_map (fun u -> u.local_eqs) used)

type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
  alt_recursive : recursive_entry list;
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
  let at_solution =
    map_pat ~term:substitute
      ~var:(fun x ->
        match List.assoc_opt x solved with Some p -> p | None -> PVar x)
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
  { alt_links = links; alt_equations = residuals @ subject;
    alt_recursive =
      List.map
        (fun re ->
           { re with
             re_indices = Option.map (List.map at_solution) re.re_indices })
        br.br_recursive }

(* The operations an assembly of alternatives is read with: a conjunct, a
   witness over what follows it, and the conjunction and the disjunction of
   two parts.  [formulas] builds the formula, and [sizes] and [estimates]
   measure it from the measures of its conjuncts. *)
type 'a assembly = {
  as_conjunct : coqterm -> 'a;
  as_witness : string -> 'a -> 'a;
  as_and : 'a -> 'a -> 'a;
  as_or : 'a -> 'a -> 'a;
}

let formulas = {
  as_conjunct = Fun.id;
  as_witness = (fun y f -> mk_exists y type_any f);
  as_and = mk_and;
  as_or = mk_or;
}

(* The conjunction of the links of [alt], then its equations and then the
   parts [below], the conjuncts for which [keep] holds, each witness
   binding what follows it; [None] where nothing is left, a witness over
   nothing stating nothing. *)
let kept alg ~keep ~below alt =
  List.fold_right
    (fun link body ->
       match link, body with
       | Witness _, None -> None
       | Witness y, Some f -> Some (alg.as_witness y f)
       | Conjunct c, _ when not (keep c) -> body
       | Conjunct c, None -> Some (alg.as_conjunct c)
       | Conjunct c, Some f -> Some (alg.as_and (alg.as_conjunct c) f))
    alt.alt_links
    (match
       List.map alg.as_conjunct (List.filter keep alt.alt_equations) @ below
     with
     | [] -> None
     | parts -> Some (join_right alg.as_and parts))

let formula_of_alternative alt =
  let alt =
    if alt.alt_equations = [] then { alt with alt_equations = [Const "$True"] }
    else alt
  in
  Option.get (kept formulas ~keep:(fun _ -> true) ~below:[] alt)

let conjuncts alt =
  List.filter_map (function Conjunct c -> Some c | Witness _ -> None)
    alt.alt_links
  @ alt.alt_equations

let common_conjuncts alternatives =
  let escapes alt c =
    List.exists
      (function Witness y -> var_occurs y c | Conjunct _ -> false)
      alt.alt_links
  in
  match alternatives with
  | first :: _ ->
     List.fold_left
       (fun shared c ->
          if List.mem c shared ||
               List.exists
                 (fun alt -> escapes alt c || not (List.mem c (conjuncts alt)))
                 alternatives
          then shared
          else shared @ [c])
       [] (conjuncts first)
  | [] -> []

let shared_conjuncts alternatives =
  match alternatives with
  | _ :: _ :: _ -> common_conjuncts alternatives
  | _ -> []

type consequent =
  | Negation
  | Implication of coqterm
  | Nothing

let inverse_consequent alternatives =
  match alternatives with
  | [] -> Negation
  | _ ->
     Implication
       (join_right mk_or (List.map formula_of_alternative alternatives))

(* The consequent of [pattern_consequent], read with [alg]: none where no
   alternative is left, the conjunction of the hoisted conjuncts and the
   disjunction of what is left of the alternatives, and nothing where that
   states nothing.  The parts [below] close each alternative, after its
   equations ([kept]); a caller gives them only to a single alternative,
   whose witnesses they may mention. *)
type 'a assembled = No_alternative | Assembled of 'a | Says_nothing

let assemble alg ~premises ~below alternatives =
  match alternatives with
  | [] -> No_alternative
  | _ ->
     let unstated c = not (List.mem c premises) in
     let hoisted = List.filter unstated (shared_conjuncts alternatives) in
     let keep c = unstated c && not (List.mem c hoisted) in
     let parts = List.map (kept alg ~keep ~below) alternatives in
     let hoisted = List.map alg.as_conjunct hoisted in
     match hoisted, List.mem None parts with
     | [], true -> Says_nothing
     | _, true -> Assembled (join_right alg.as_and hoisted)
     | _, false ->
        Assembled
          (List.fold_right alg.as_and hoisted
             (join_right alg.as_or (List.filter_map Fun.id parts)))

let pattern_consequent ~premises alternatives =
  match assemble formulas ~premises ~below:[] alternatives with
  | No_alternative -> Negation
  | Assembled c -> Implication c
  | Says_nothing -> Nothing

let rule ~outer ~atom consequent =
  outer
    (match consequent with
     | Negation -> mk_not atom
     | Implication c -> mk_impl atom c
     | Nothing -> mk_impl atom (Const "$True"))

let weaker_guards br solved =
  List.filter_map
    (fun (y, ys) ->
       if List.exists (fun z -> List.mem_assoc z solved) ys then Some y
       else None)
    br.br_computed

let size = term_size

type polarity = Positive | Negative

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
       begin match flatten_app fm with
       | (Var _, _) -> (literal, literal)
       | (Const c, _) when not (is_logop c) -> (literal, literal)
       | (Const "=", [_; _; _]) -> (literal, literal)
       | _ -> raise Not_estimable
       end
    | _ -> raise Not_estimable
  in
  match both fm with
  | (asserted, denied) ->
     Some (match polarity with Positive -> asserted | Negative -> denied)
  | exception Not_estimable -> None

let sizes = {
  as_conjunct = size;
  as_witness = (fun _ n -> n + 2);
  as_and = (fun a b -> a + b + 3);
  as_or = (fun a b -> a + b + 3);
}

let estimates = {
  as_conjunct =
    (fun c ->
       match clause_estimate Positive c with
       | Some estimate -> estimate
       | None -> raise Not_estimable);
  as_witness = (fun _ estimate -> estimate);
  as_and = conjoin;
  as_or = disjoin;
}

let simplifies ~targets br solved residual =
  let nontrivial pairs =
    List.length
      (List.filter (fun (t, p) -> term_of_pat t <> term_of_pat p) pairs)
  in
  solved <> [] ||
    nontrivial residual < nontrivial (List.combine targets br.br_indices)

type local_limits = {
  ll_survivors : int;
  ll_layers : int;
  ll_size : int;
  ll_clauses : int option;
}

type local_fact =
  | Full_fact of coqterm
  | Common_fact of string * coqterm
  | No_fact of string

type 'n layer = {
  ly_node : 'n;
  ly_targets : pat list;
  ly_constructors : int;
  ly_stated : coqterm list;
  ly_survivors : (alternative * bool) list;
  ly_used : used list;
}

type 'n offer =
  | Layer of 'n layer
  | No_layer
  | Refused

type 'n local_chain = {
  lc_fact : local_fact;
  lc_layers : 'n layer list;
  lc_equalities : string list;
  lc_cut : string option;
}

(* A record of a local fact, by how it is read with an assembly: [None]
   where it states nothing. *)
type record = { read_with : 'a. 'a assembly -> 'a option }

(* Whether [record] is within [limits], measured from its conjuncts before
   it is built, or why it is not. *)
let measured limits record =
  match record.read_with sizes with
  | None -> Error "says nothing"
  | Some n when n > limits.ll_size -> Error "size"
  | Some _ ->
     let estimate =
       try record.read_with estimates with Not_estimable -> None
     in
     match limits.ll_clauses, estimate with
     | Some allowance, Some (clauses, _)
          when clauses <= allowance && clauses < clause_estimate_cap ->
        Ok ()
     | None, _ -> Error "estimate"
     | Some _, _ -> Error "clauses"

let built record = Option.get (record.read_with formulas)

(* What a layer states: the alternatives of its survivors, or the
   conjuncts common to them. *)
type layer_record =
  | Alternatives of alternative list
  | Conjuncts of coqterm list

(* A layer of a fact with its record, the layer it is attached below, and
   the layers attached below its one survivor, in the order attached. *)
type 'n attached = {
  at_layer : 'n layer;
  at_record : layer_record;
  at_parent : 'n attached option;
  mutable at_below : 'n attached list;
}

(* The record of [at], with the layers attached below it, read with [alg]:
   the alternatives as [pattern_consequent] assembles them with the typings
   that the layer states as the premises, each layer below closing its one
   alternative ([assemble]), or [$False] with no alternative; or the
   conjunction of the common conjuncts. *)
let rec read_attached alg at =
  match at.at_record with
  | Conjuncts cs -> Some (join_right alg.as_and (List.map alg.as_conjunct cs))
  | Alternatives alternatives ->
     match
       assemble alg ~premises:at.at_layer.ly_stated
         ~below:(List.filter_map (read_attached alg) at.at_below)
         alternatives
     with
     | No_alternative -> Some (alg.as_conjunct (Const "$False"))
     | Assembled a -> Some a
     | Says_nothing -> None

let record_of at = { read_with = (fun alg -> read_attached alg at) }

(* What the decision of a local fact makes of a layer, before the
   allowances of the size and the clauses: the full record of its
   survivors; the conjuncts common to them that the layer does not state,
   with why there is no full record; or why there is neither. *)
type decision =
  | Full_record of alternative list
  | Common_record of string * coqterm list
  | No_record of string

(* The common conjuncts of [layer] with [why], the reason there is no full
   record, or why there is none either. *)
let common_record layer why =
  match
    List.filter (fun c -> not (List.mem c layer.ly_stated))
      (common_conjuncts (List.map fst layer.ly_survivors))
  with
  | [] -> Error (why ^ "; no common conjunct")
  | cs -> Ok (why, cs)

let decide limits layer =
  let alternatives = List.map fst layer.ly_survivors in
  let survived = List.length alternatives in
  let full =
    { at_layer = layer; at_record = Alternatives alternatives;
      at_parent = None; at_below = [] }
  in
  let constructors = layer.ly_constructors in
  let without_full why =
    match common_record layer why with
    | Ok (why, cs) -> Common_record (why, cs)
    | Error why -> No_record why
  in
  if (record_of full).read_with sizes = None then No_record "says nothing"
  else if survived > limits.ll_survivors then without_full "survivors"
  else if not (constructors > survived || constructors = 1 ||
                 List.exists snd layer.ly_survivors)
  then
    without_full "no simplification"
  else
    Full_record alternatives

type stop = No_demand | Depth | Size | Clauses | Work

let string_of_stop stop =
  match stop with
  | No_demand -> "no demand"
  | Depth -> "depth"
  | Size -> "size"
  | Clauses -> "clauses"
  | Work -> "work"

type limits = {
  lm_depth : int;
  lm_size : int;
  lm_clauses : int option;
  lm_work : int;
}

type 'c visit = {
  vs_demands : string list;
  vs_size : int;
  vs_clauses : int option;
  vs_candidate : 'c;
}

type 'n child = {
  ch_work : int;
  ch_build : unit -> 'n option;
}

type ('n, 'c) cover_oracle = {
  co_targets : 'n -> pat list;
  co_work : 'n -> int;
  co_visit : 'n -> 'c visit;
  co_split : 'n -> string -> 'n child Seq.t option;
}

type 'c leaf = {
  lf_ordinal : int;
  lf_targets : pat list;
  lf_visited : bool;
  lf_visit : 'c visit option;
  lf_stop : stop;
}

type 'c cover = {
  cv_leaves : 'c leaf list;
  cv_limits : limits;
  cv_size : int;
  cv_clauses : int;
  cv_work : int;
}

let is_root lf =
  List.for_all (function PVar _ -> true | _ -> false) lf.lf_targets

let visit_work tm ~local_eqs ~targets =
  let targets_size =
    List.fold_left
      (fun n p -> saturating_add n (unfolded_size local_eqs p)) 0 targets
  in
  let item_size = function
    | Field (_, g) -> term_size g
    | Payload p -> term_size p
  in
  List.fold_left
    (fun n br ->
       saturating_add n
         (saturating_add targets_size
            (sum item_size br.br_telescope + sum pat_size br.br_indices
             + match br.br_spine with Some t -> term_size t | None -> 0)))
    (term_size tm.tm_atom) tm.tm_branches

(* The variables of [targets] that are patterns themselves, not inside a
   translated term, in the order of a left-to-right, pre-order walk, each
   once. *)
let pat_variables targets =
  let rec walk acc p =
    match p with
    | PVar x -> if List.mem x acc then acc else x :: acc
    | PCtor (_, _, fs) -> List.fold_left walk acc fs
    | PStuck _ -> acc
  in
  List.rev (List.fold_left walk [] targets)

let instance_targets general specific =
  let rename prefix targets =
    List.fold_left
      (fun targets (i, x) ->
         List.map (subst_pat x (PVar (prefix ^ string_of_int i))) targets)
      targets
      (List.mapi (fun i x -> (i, x)) (pat_variables targets))
  in
  let general = rename "#g" general in
  let specific = rename "#s" specific in
  let solution = Hashtbl.create 8 in
  let rec solve p q =
    match p, q with
    | PVar x, _ ->
       if not (Hashtbl.mem solution x) then Hashtbl.add solution x q
    | PCtor (_, _, fs), PCtor (_, _, fs')
      when List.compare_lengths fs fs' = 0 ->
       List.iter2 solve fs fs'
    | _ -> ()
  in
  List.compare_lengths general specific = 0
  && begin
    List.iter2 solve general specific;
    let instance =
      Hashtbl.fold (fun x q -> List.map (subst_pat x q)) solution general
    in
    List.equal same_pat instance specific
  end

(* A node of the walk: the oracle's node, the variables its survivors
   demand a split of, its visit ([None] at the root, which has no
   candidate), the layer of each variable of its targets, and its charge in
   size and in clauses. *)
type ('n, 'c) entry = {
  en_node : 'n;
  en_demands : string list;
  en_visit : 'c visit option;
  en_layers : (string * int) list;
  en_charge : int * int;
}

(* What came of the children of a split, each built and visited in turn:
   all of them, or the first that was not represented, had an unknown
   clause estimate, or did not fit in what was left of the work. *)
type ('n, 'c) split =
  | Children of ('n, 'c) entry list
  | Unrepresented
  | Unknown_estimate
  | Out_of_work

let walk_cover limits ~charged oracle root =
  let work = ref 0 in
  (* [cost] charged, if it fits in what is left; nothing that it pays for
     is built before *)
  let afford cost =
    cost <= limits.lm_work - !work && (work := !work + cost; true)
  in
  let leaves = ref [] in
  let leaf ?(visited = true) entry stop =
    leaves :=
      { lf_ordinal = List.length !leaves + 1;
        lf_targets = oracle.co_targets entry.en_node;
        lf_visited = visited; lf_visit = entry.en_visit; lf_stop = stop }
      :: !leaves
  in
  (* a count at the cap stands for any count from the cap up, so it is
     within no allowance *)
  let fits count allowance =
    count < clause_estimate_cap && count <= allowance
  in
  let layer entry x =
    match List.assoc_opt x entry.en_layers with Some l -> l | None -> 0
  in
  (* the children of [entry] at [k], each built once its work is charged,
     and visited once the work of its visit is *)
  let split entry k children =
    let rec next acc children =
      match children () with
      | Seq.Nil -> Children (List.rev acc)
      | Seq.Cons (child, rest) ->
         if not (afford child.ch_work) then Out_of_work else
         match child.ch_build () with
         | None -> Unrepresented
         | Some node ->
            if not (afford (oracle.co_work node)) then Out_of_work else
            let v = oracle.co_visit node in
            match v.vs_clauses with
            | None -> Unknown_estimate
            | Some clauses ->
               let targets = oracle.co_targets node in
               let layers =
                 List.map
                   (fun x ->
                      (x,
                       match List.assoc_opt x entry.en_layers with
                       | Some l -> l
                       | None -> layer entry k + 1))
                   (pat_variables targets)
               in
               next
                 ({ en_node = node; en_demands = v.vs_demands;
                    en_visit = Some v; en_layers = layers;
                    en_charge =
                      if charged targets v.vs_candidate then
                        (v.vs_size, clauses)
                      else
                        (0, 0) } :: acc)
                 rest
    in
    next [] children
  in
  (* the charge of the family *)
  let rec walk (size, clauses) queue =
    match queue with
    | [] -> (size, clauses)
    | entry :: rest ->
       let stay stop = leaf entry stop; walk (size, clauses) rest in
       let (below, at_limit) =
         List.partition
           (fun x -> layer entry x < limits.lm_depth)
           (List.filter
              (fun x -> List.mem x entry.en_demands)
              (pat_variables (oracle.co_targets entry.en_node)))
       in
       let unsplit = if at_limit = [] then No_demand else Depth in
       let out_of_work () =
         List.iter (fun entry -> leaf entry Work) queue;
         (size, clauses)
       in
       (* the split at the first of [ks] that the oracle can split, tried
          while some work is left *)
       let rec attempt clause_allowance ks =
         match ks with
         | [] -> stay unsplit
         | _ :: _ when !work >= limits.lm_work -> out_of_work ()
         | k :: ks' ->
            match oracle.co_split entry.en_node k with
            | None -> attempt clause_allowance ks'
            | Some children ->
               match split entry k children with
               | Unrepresented -> attempt clause_allowance ks'
               | Out_of_work -> out_of_work ()
               | Unknown_estimate -> stay Clauses
               | Children children ->
                  let (own_size, own_clauses) = entry.en_charge in
                  let (size', clauses') =
                    List.fold_left
                      (fun (s, c) child ->
                         let (s', c') = child.en_charge in
                         (saturating_add s s', saturating_add c c'))
                      (size - own_size, clauses - own_clauses) children
                  in
                  if not (fits size' limits.lm_size) then stay Size
                  else if not (fits clauses' clause_allowance) then
                    stay Clauses
                  else walk (size', clauses') (rest @ children)
       in
       match below, limits.lm_clauses with
       | [], _ -> stay unsplit
       | _, None -> stay Clauses
       | _, Some clause_allowance -> attempt clause_allowance below
  in
  let root_entry demands =
    { en_node = root; en_demands = demands; en_visit = None;
      en_layers =
        List.map (fun x -> (x, 0)) (pat_variables (oracle.co_targets root));
      en_charge = (0, 0) }
  in
  let (size, clauses) =
    if afford (oracle.co_work root) then
      walk (0, 0) [root_entry (oracle.co_visit root).vs_demands]
    else
      (leaf ~visited:false (root_entry []) Work; (0, 0))
  in
  { cv_leaves = List.rev !leaves; cv_limits = limits; cv_size = size;
    cv_clauses = clauses; cv_work = !work }

type solved_fields = {
  sf_solved : int;
  sf_weaker : int;
}

type candidate = {
  cd_variables : formal list;
  cd_survivors : string list;
  cd_eliminated : int;
  cd_solved : int;
  cd_fields : solved_fields;
  cd_dependent : bool;
  cd_recursive : recursive_entry list;
  cd_states_nothing : bool;
  cd_side : bool;
  cd_rule : coqterm;
}

type side = Antecedent | Consequent

(* The size of the tuple [ps] at the side [side] and the occurrences of its
   variables, one per occurrence, each the term [Var x]; [None] for a
   consequent with a term that is not first-order or a constructor of a
   type [finite_ctor] rejects, which counts one, with no occurrence, in an
   antecedent.  With [rigid], a stuck constant [PStuck (Const c)] counts as
   a variable, of size one with its occurrences, the term [Const c].  Only
   a stuck constant that is a pattern itself counts so; a constant inside a
   translated term, a parameter of a constructor or a stuck application, is
   weighed as without [rigid], which only makes the test more
   conservative. *)
let tuple_measure side ~finite_ctor ~rigid ps =
  let opaque () =
    match side with Antecedent -> Some (1, []) | Consequent -> None
  in
  let both f a b =
    Option.bind (f a) (fun (n, xs) ->
      Option.map (fun (n', xs') -> (n + n', xs @ xs')) (f b))
  in
  let rec term t =
    match t with
    | Var _ -> Some (1, [t])
    | Const _ -> Some (1, [])
    | App (a, b) ->
       Option.map (fun (n, xs) -> (n + 1, xs)) (both term a b)
    | _ -> opaque ()
  in
  let rec pattern p =
    match p with
    | PVar x -> Some (1, [Var x])
    | PStuck (Const _ as t) when rigid -> Some (1, [t])
    | PCtor (d, qs, fs) when finite_ctor d ->
       List.fold_left
         (fun acc arg ->
            Option.bind acc (fun (n, xs) ->
              Option.map (fun (n', xs') -> (n + 1 + n', xs' @ xs)) arg))
         (Some (1, []))
         (List.map term qs @ List.map pattern fs)
    | PCtor _ | PStuck _ -> opaque ()
  in
  List.fold_left
    (fun acc p ->
       Option.bind acc (fun (n, xs) ->
         Option.map (fun (n', xs') -> (n + n', xs' @ xs)) (pattern p)))
    (Some (0, [])) ps

(* [descends] where, with [rigid], a stuck constant counts as a variable
   ([tuple_measure]) *)
let measured_descent ~rigid ~finite_ctor antecedent consequent =
  match
    tuple_measure Antecedent ~finite_ctor ~rigid antecedent,
    tuple_measure Consequent ~finite_ctor ~rigid consequent
  with
  | Some (a, xs), Some (c, ys) ->
     let count x zs = List.length (List.filter (( = ) x) zs) in
     c < a && List.for_all (fun y -> count y ys <= count y xs) ys
  | _ -> false

let descends ~finite_ctor = measured_descent ~rigid:false ~finite_ctor

(* Whether the recursive entry [re] of a branch at [targets] is known, at
   the same parameters, of a family for which [finite] holds, and its
   indices, as [read] gives them, descend from the targets
   ([measured_descent] with [rigid], a constructor [d] finite where [finite
   (ctor_inductive d)] holds); indices that [read] gives none of do not
   descend. *)
let descending ~rigid ~finite ~ctor_inductive ~read ~targets re =
  re.re_same_params && finite re.re_family &&
    match Option.bind re.re_indices read with
    | Some indices ->
       measured_descent ~rigid
         ~finite_ctor:(fun d -> finite (ctor_inductive d)) targets indices
    | None -> false

let emission ~finite ~ctor_inductive ~targets c =
  if c.cd_side then Error "side axiom"
  else if c.cd_eliminated = 0 && c.cd_solved = 0 then
    Error "no simplification"
  else if c.cd_states_nothing then Error "says nothing"
  else if
    not (List.for_all
           (descending ~rigid:false ~finite ~ctor_inductive
              ~read:(fun indices -> Some indices) ~targets)
           c.cd_recursive)
  then
    Error "recursion"
  else Ok ()

let local_fact limits ~finite ~ctor_inductive ~local_eqs offer root =
  let chain fact layers cut =
    { lc_fact = fact; lc_layers = layers;
      lc_equalities =
        consulted_equalities (List.concat_map (fun l -> l.ly_used) layers);
      lc_cut = cut }
  in
  let no_fact why = chain (No_fact why) [] None in
  let at_root record =
    { at_layer = root; at_record = record; at_parent = None; at_below = [] }
  in
  let common_fact why cs =
    let record = record_of (at_root (Conjuncts cs)) in
    match measured limits record with
    | Ok () -> chain (Common_fact (why, built record)) [root] None
    | Error why_not -> no_fact (why ^ "; common " ^ why_not)
  in
  let unfolded_sizes ps =
    List.fold_left (fun n p -> saturating_add n (unfolded_size local_eqs p))
      0 ps
  in
  (* the entries of the one survivor of [at] that a layer is attached at:
     those whose indices descend from the targets of [at], both at their
     unfolding.  The measure of a consequent is at least its size, and
     that of an antecedent less than twice its size, so indices whose
     unfolded size is at least twice that of the targets do not descend,
     and are not unfolded. *)
  let descent at =
    match at.at_record with
    | Alternatives [alt] ->
       let targets = at.at_layer.ly_targets in
       let bound = saturating_mul 2 (unfolded_sizes targets) in
       let read indices =
         if unfolded_sizes indices < bound then
           Some (List.map (unfolded_pattern local_eqs) indices)
         else None
       in
       let targets = List.map (unfolded_pattern local_eqs) targets in
       List.filter_map
         (fun re ->
            if descending ~rigid:true ~finite ~ctor_inductive ~read ~targets
                 re
            then Some (at, re)
            else None)
         alt.alt_recursive
    | Alternatives _ | Conjuncts _ -> []
  in
  (* the conjuncts of the one alternative of [at] and of each layer above
     it *)
  let rec stated_above at =
    (match at.at_record with
     | Alternatives [alt] -> conjuncts alt
     | Alternatives _ | Conjuncts _ -> [])
    @ match at.at_parent with Some parent -> stated_above parent | None -> []
  in
  let rec path at =
    match at.at_parent with
    | Some parent -> path parent @ [at.at_layer]
    | None -> [at.at_layer]
  in
  if limits.ll_layers < 1 then no_fact "layers"
  else
    match decide limits root with
    | No_record why -> no_fact why
    | Common_record (why, cs) -> common_fact why cs
    | Full_record alternatives ->
       let top = at_root (Alternatives alternatives) in
       let whole = record_of top in
       (* the fact with the layers [attached], the latest first, and the
          entries [queue] to attach a layer at, breadth-first *)
       let rec walk attached queue =
         let finish cut =
           chain (Full_fact (built whole)) (List.rev attached) cut
         in
         match queue with
         | [] -> finish None
         | _ :: _ when List.length attached >= limits.ll_layers ->
            finish (Some "layers")
         | (parent, re) :: rest ->
            match offer parent.at_layer.ly_node re with
            | Refused -> finish (Some "work")
            | No_layer -> walk attached rest
            | Layer layer ->
               let layer =
                 { layer with
                   ly_stated = layer.ly_stated @ stated_above parent }
               in
               let below record =
                 { at_layer = layer; at_record = record;
                   at_parent = Some parent; at_below = [] }
               in
               (* the layer attached with [record], where the whole fact
                  with it is within the allowances *)
               let attach record =
                 let at = below record in
                 let before = parent.at_below in
                 parent.at_below <- before @ [at];
                 match measured limits whole with
                 | Ok () -> walk (layer :: attached) (rest @ descent at)
                 | Error why ->
                    parent.at_below <- before;
                    finish (Some why)
               in
               match decide limits layer with
               | No_record _ -> walk attached rest
               | Full_record [] ->
                  let falsity =
                    { read_with =
                        (fun alg -> Some (alg.as_conjunct (Const "$False"))) }
                  in
                  begin match measured limits falsity with
                  | Ok () ->
                     chain (Full_fact (built falsity))
                       (path (below (Alternatives []))) None
                  | Error why -> finish (Some why)
                  end
               | Full_record alternatives -> attach (Alternatives alternatives)
               | Common_record (_, cs) -> attach (Conjuncts cs)
       in
       match measured limits whole with
       | Ok () -> walk [root] (descent top)
       | Error why ->
          match common_record root why with
          | Ok (why, cs) -> common_fact why cs
          | Error why -> no_fact why

(* [x] without the prefix [var_] and the suffix [_<digits>] that
   [refresh_varname] adds, where it has both *)
let name_stem x =
  let prefix = "var_" in
  let n = String.length prefix in
  if Hhlib.string_begins_with x prefix then
    let base = String.sub x n (String.length x - n) in
    match String.rindex_opt base '_' with
    | Some i
         when i > 0 && i < String.length base - 1 &&
                String.for_all
                  (fun c -> c >= '0' && c <= '9')
                  (String.sub base (i + 1) (String.length base - i - 1)) ->
       String.sub base 0 i
    | _ -> base
  else
    x

(* [tm] with every variable name, bound or free, replaced by [rename] of
   it *)
let rename_names rename =
  map_coqterm (fun _ tm ->
    match tm with
    | Var x -> Var (rename x)
    | Lam (x, ty, body) -> Lam (rename x, ty, body)
    | Prod (x, ty, body) -> Prod (rename x, ty, body)
    | Quant (op, (x, ty, body)) -> Quant (op, (rename x, ty, body))
    | Let (value, (x, ty, body)) -> Let (value, (rename x, ty, body))
    | Fix (cft, k, recargs, names, types, bodies) ->
       Fix (cft, k, recargs, List.map rename names, types, bodies)
    | _ -> tm)

let refresh_cover cover =
  let renaming = Hashtbl.create 16 in
  let rename x =
    match Hashtbl.find_opt renaming x with
    | Some y -> y
    | None ->
       let y = refresh_varname (name_stem x) in
       Hashtbl.add renaming x y;
       y
  in
  let term = rename_names rename in
  let formal = function
    | Informative (x, g) -> Informative (rename x, Option.map term g)
    | Proof (x, prop) -> Proof (rename x, term prop)
  in
  let pattern = map_pat ~term ~var:(fun x -> PVar (rename x)) in
  let candidate c =
    { c with
      cd_variables = List.map formal c.cd_variables;
      cd_recursive =
        List.map
          (fun re ->
             { re with
               re_subject = Option.map rename re.re_subject;
               re_indices = Option.map (List.map pattern) re.re_indices })
          c.cd_recursive;
      cd_rule = term c.cd_rule }
  in
  { cover with
    cv_leaves =
      List.map
        (fun lf ->
           { lf with
             lf_targets = List.map pattern lf.lf_targets;
             lf_visit =
               Option.map
                 (fun v ->
                    { v with
                      vs_demands = List.map rename v.vs_demands;
                      vs_candidate = candidate v.vs_candidate })
                 lf.lf_visit })
        cover.cv_leaves }
