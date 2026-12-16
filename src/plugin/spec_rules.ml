open Hammer_lib
open Coqterms

(* A constructor of a coinductive type is a [PCtor] too, so a caller that
   needs a well-founded order on patterns must ask for finiteness. *)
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

(* The translated terms in a pattern bind no variable, so [substvar] renames
   no binder in them; otherwise a substituted term would differ from the
   same term written elsewhere, and the syntactic comparisons of
   [match_indices] would fail. *)
let subst_pat y p =
  let tm = term_of_pat p in
  let term t = if var_occurs y t then substvar y tm t else t in
  map_pat ~term ~var:(fun x -> if x = y then p else PVar x)

(* whether two patterns have one term; the terms are built only for a
   constructor against a stuck term *)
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

(* An occurrence is known where its translation is the family's atom, its
   declared type is an application of that family, and the retained
   arguments of the atom can be matched to the declared ones by their count
   (every proof argument dropped, or every one kept).  Otherwise, as for a
   family under a binder ([nat -> fan A n]), nested in another type
   ([list rose]) or under a definition ([id (evi n)]), nothing is known of
   it.  A sibling of the block at the parameters of the instance is at the
   same parameters, since the sibling's template at that instance applies
   to it; a non-uniform parameter ([nest (A * A)] in [nest A]) is not.

   Nothing is unfolded, and Rocq admits no occurrence hidden in a
   definition, which is declared before the block.  A missed occurrence
   bears on the termination of proof search only, never on soundness: a
   rule is a consequence of the generic inverse whatever its occurrences. *)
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
}

type formal =
  | Informative of string * coqterm option
  | Proof of string * coqterm

(* The pieces of a branch can mention the informative index formals, though
   no index of a constructor does: a lifted symbol ([$_lam_], [$_type_]) is
   applied to each variable of the context that its term mentions or that a
   later type mentions ([Coqterms.get_fvars]), and the type of the subject
   mentions every formal.  So the index of [fnd : forall f, fni f -> fni
   (fun x => S (f x))] is [PStuck($_lam_ @ i @ f)] at the formal [i].  This
   is sound, since the axioms of a lifted symbol quantify over every
   argument.  The subject and the proof formals occur in no piece. *)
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
        br.br_recursive }

let formal_name = function Informative (x, _) | Proof (x, _) -> x

(* A name that the template does not bind, such as a variable of the
   context of a template at actual parameters, is left as it is. *)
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

(* The substitution, on terms and on pattern variables, that puts [tm] at
   the parameters [params] and at [targets], one per informative index
   formal.  [dsubst] renames the binders of a term it substitutes in, so
   nothing is captured. *)
let instance_substitution tm ~params ~targets =
  let param_formals = List.map formal_name tm.tm_params in
  let formals =
    List.filter_map (function Informative (x, _) -> Some x | Proof _ -> None)
      tm.tm_formals
  in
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

(* No field of [br] may occur free in a target.  The parameter formals and
   the field names are kept; the atom and the subject are the caller's. *)
let branch_at_targets tm ~targets br =
  let params = List.map formal_name tm.tm_params in
  let (term, var) = instance_substitution tm ~params ~targets in
  map_branch ~term ~var ~name:Fun.id br

(* The informative index formals are replaced by [variables], followed by
   the proof formals; the subject is kept.  No field of a branch may occur
   in a target or be named as one of [params] or [variables], which the
   substitution would confuse with it. *)
let template_at_targets tm ~params ~variables ~targets =
  let (term, var) = instance_substitution tm ~params ~targets in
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
    tm_branches = List.map (map_branch ~term ~var ~name:Fun.id) tm.tm_branches }

(* A count at the cap stands for every count from the cap up.  A sum of two
   counts is below [max_int], and a product is checked before it is
   computed, so neither overflows. *)
let clause_estimate_cap = max_int / 4

let saturating_add a b = min clause_estimate_cap (a + b)

let saturating_mul a b =
  if b = 0 then 0
  else if a > clause_estimate_cap / b then clause_estimate_cap
  else a * b

let sum f xs = List.fold_left (fun n x -> n + f x) 0 xs

(* A fold over a pattern. *)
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

(* The nodes of a pattern, saturating: a constructor counts one besides its
   parameters and fields, and a stuck term [t] counts [stuck t]. *)
let sizes ~stuck = {
  rd_var = (fun _ -> 1);
  rd_ctor =
    (fun _ qs ns ->
       List.fold_left saturating_add (saturating_add 1 (sum term_size qs)) ns);
  rd_stuck = stuck;
}

let patterns = {
  rd_var = (fun x -> PVar x);
  rd_ctor = (fun d qs fs -> PCtor (d, qs, fs));
  rd_stuck = (fun t -> PStuck t);
}

let pat_size = read_pat (sizes ~stuck:term_size)

type local_equalities = {
  (* the constructor replacing a stuck term, with its equality's name *)
  eqs_replacements : (coqterm, string * pat) Hashtbl.t;
  (* the first equality between two terms, in both orientations *)
  eqs_identifications : (coqterm * coqterm, string) Hashtbl.t;
  (* the unfolded size of each replaced stuck term *)
  eqs_unfolded : (coqterm, int) Hashtbl.t;
  (* the unfolded pattern of a replaced stuck term, filled on demand *)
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
   recursively, each such reading kept in [memo]. *)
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

(* The stuck terms of [p] that are patterns themselves, prepended to
   [acc]. *)
let rec stuck_terms acc p =
  match p with
  | PStuck s -> s :: acc
  | PCtor (_, _, fs) -> List.fold_left stuck_terms acc fs
  | PVar _ -> acc

(* The replacement of a stuck term is the constructor of the first equality
   between it and a constructor, on either side.  One that can lead back to
   its term is dropped: such an equality is contradictory for data
   inductives, and replacing along it would not end.  Each cycle search
   visits a stuck term once, so this is at most quadratic in the total size
   of the sides. *)
let prepare_local_equalities eqs =
  let add_first table key value =
    if not (Hashtbl.mem table key) then Hashtbl.add table key value
  in
  let count = 2 * List.length eqs + 1 in
  let ctor_sides = Hashtbl.create count in
  let identifications = Hashtbl.create count in
  List.iter
    begin fun (eq, l, r) ->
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
  (* whether replacing [t] can lead back to [t] *)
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
  (* with no cycle left, the unfolding ends *)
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

(* The number of nodes of [p] at its unfolding by the replacements of
   [eqs], as [sizes] counts them.  A shared unfolding ([k1 = (k2, k2)], [k2
   = (k3, k3)], ...) grows exponentially, so the counts saturate. *)
let unfolded_size eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded
    (sizes ~stuck:term_size) p

(* The pattern that [unfolded_size] counts.  Its unfoldings are shared, but
   a walk of it visits them whole, so a caller unfolds only a pattern whose
   unfolded size it has charged. *)
let unfolded_pattern eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded_patterns patterns p

type outcome =
  | Clash
  | Match of (string * pat) list * (pat * pat) list

type used = { local_eqs : string list }

(* The fields of [br] are fresh: none occurs in a target or in a side of a
   local equality.  A [PVar] on the pattern side that is not a field is
   rigid, as the targets are.  [Coq_erasure.ctor_inductive] must answer for
   every constructor in the inputs.  At a pair (target, pattern):

   - a pattern equal to its target is deleted;
   - a field [PVar y] is solved, [y := target];
   - two constructors of one inductive clash if they differ.  Equal ones are
     decomposed when they have as many fields and their parameters are
     pairwise equal or the two sides of a local equality; otherwise the pair
     is a residual, since equal constructor terms need not have equal
     parameters;
   - a stuck target against a constructor is replaced by the constructor
     that a local equality gives it;
   - a constructor target against a variable or a stuck pattern that holds
     no field is exchanged, so that a stuck pattern can be replaced;
   - any other pair is a residual.

   A solution is applied to the pairs not yet compared and to the
   residuals, and a residual it changes is compared again first.  A pair
   met again is dropped, so each residual is kept once: [(n, n, n)] at
   [(i, j, j)] solves [n := i] and leaves [j = i].

   A field that three or more targets meet as a bare variable is compared
   with the first of them only, so the outcome can depend on the order of
   the positions: with [e : k = O], [(n, n, n)] at [(k, k', S m)] clashes
   through [e], and at [(k', k, S m)] leaves [k = k'] and [k' = S m].

   There is no reduction and no search, and each pair is compared once.
   The sides of the pairs are sub-patterns of the targets, of the sides of
   the local equalities and of the indices with the solutions substituted,
   so the comparisons are polynomially many however long the chains of
   replacements, and a step looks the equalities up in tables. *)
let match_indices ~local_eqs ~targets br =
  let fields = field_names br in
  let field_in p = List.find_opt (fun y -> pat_mentions y p) fields in
  let consulted = ref [] in
  let clash = ref false in
  let consult e =
    if not (List.mem e !consulted) then consulted := e :: !consulted
  in
  (* the local equalities that identify the target's parameters with the
     pattern's, pair by pair, if every pair is equal or identified *)
  let rec identify acc qs1 qs2 =
    match qs1, qs2 with
    | [], [] -> Some (List.rev acc)
    | q1 :: qs1', q2 :: qs2' when q1 = q2 -> identify acc qs1' qs2'
    | q1 :: qs1', q2 :: qs2' ->
       begin match Hashtbl.find_opt local_eqs.eqs_identifications (q1, q2) with
       | Some e -> identify (e :: acc) qs1' qs2'
       | None -> None
       end
    | _ -> None
  in
  (* [pairs] are still to compare, left to right; [solved] and [residual]
     are in reverse order.  No target side holds a field: the targets and
     the equalities hold none, a solution is substituted away, and only a
     pair whose pattern side holds none is exchanged.  So a field met as
     [PVar] is unsolved, and a solution holds no field.

     Dropping a pair met again removes only a duplicate: its comparison is
     finished, and a solution in it would have solved one of its own
     fields, which no later pair holds; so it solved none, and no solution
     changed its residuals.
     The walk ends: an exchange and a replacement keep the total size of
     the two sides at their unfolding, which is finite since no replacement
     is cyclic, and a decomposition shrinks it.  Pairs are first-order, so
     structural equality is their identity. *)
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
           when Coq_erasure.ctor_inductive d1 =
                  Coq_erasure.ctor_inductive d2 ->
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
                 walk solved residual (List.combine fs1 fs2 @ rest)
              | _ -> keep ()
              end
         | PStuck tm, PCtor _ ->
            begin match Hashtbl.find_opt local_eqs.eqs_replacements tm with
            | Some (eq, u) ->
               consult eq;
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
   { local_eqs = List.rev !consulted })

(* The equalities that a fact drawn from the trials [used] rests on, those
   that clash included, sorted and each once. *)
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

(* Each unsolved field is a witness followed by its guard; a solved field
   leaves its guard at the solution.  The equations are the residuals, the
   last first, then the equation of the subject with the spine.  A conjunct
   that the substitution makes an identity is dropped, as is an identity
   residual.  The residuals need no substitution: [match_indices] gives
   them at the solution, and a solution holds no field that a witness could
   capture.  A spine with no subject raises [Hammer_errors.HammerError]. *)
let alternative ~subject br solved residual =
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

(* How an assembly of alternatives is read: [formulas] builds the formula,
   and [sizes] and [estimates] measure it from its conjuncts. *)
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

(* The links of [alt], its equations and the parts [below], keeping the
   conjuncts for which [keep] holds, each witness binding what follows it;
   [None] where nothing is left, a witness over nothing stating nothing. *)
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

(* The conjuncts common to all of [alternatives] that mention no witness of
   any of them, in their order in the first: such a conjunct holds wherever
   one of the alternatives does. *)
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

(* The conjuncts that may stand outside the disjunction. *)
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

(* The consequent of [pattern_consequent], read with [alg].  The parts
   [below] close each alternative; a caller gives them only to a single
   alternative, whose witnesses they may mention. *)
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

(* Where one alternative states nothing, the disjunction holds and is left
   out, leaving the shared conjuncts alone, or [Nothing]. *)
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

(* A physically shared subterm counts at each occurrence, as in the printed
   formula. *)
let size = term_size

type polarity = Positive | Negative

let conjoin (c, l) (d, m) = (saturating_add c d, saturating_add l m)

let disjoin (c, l) (d, m) =
  (saturating_mul c d,
   saturating_add (saturating_mul d l) (saturating_mul c m))

exception Not_estimable

(* The clauses of the conjunctive normal form got by distributing
   disjunction over conjunction in the negation normal form with the
   quantifiers dropped, before any simplification or definition that a
   clausifier might introduce.  One walk gives each subformula both
   polarities.  A literal is [(1, 1)]; [(c, L) & (d, M)] is [(c + d, L +
   M)] and [(c, L) | (d, M)] is [(c * d, d * L + c * M)].  A denied [a <=>
   b] is [(a | b) & (~a | ~b)], not the equivalent [(a & ~b) | (~a & b)],
   whose distribution would count clauses such as [a | ~a].

   An atom is a variable, a constant that is not a logical one, or an
   application of either.  [$True] and [$False] are atoms, since the TPTP
   writer prints them as [p($True)] and [p($False)]; so is [=] at three
   arguments, an equality that stands as a term, as where a template puts
   [eq A] for a parameter [R] and a field states [R x y]. *)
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

(* The generic branch is the match [Match ([], List.combine targets
   br.br_indices)]; an equation of two equal terms is counted on neither
   side. *)
let simplifies ~targets br solved residual =
  let nontrivial pairs =
    List.length
      (List.filter (fun (t, p) -> term_of_pat t <> term_of_pat p) pairs)
  in
  solved <> [] ||
    nontrivial residual < nontrivial (List.combine targets br.br_indices)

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
  lc_fact : coqterm option;
  lc_layers : 'n layer list;
  lc_equalities : string list;
}

(* A record of a local fact, read with an assembly; [None] where it states
   nothing. *)
type record = { read_with : 'a. 'a assembly -> 'a option }

(* Whether [record] states something and is within [opt_spec_hyp_size] and
   the clause allowance [clauses], measured before it is built, so that a
   fact over a limit is never built. *)
let measured ~clauses record =
  match record.read_with sizes with
  | None -> false
  | Some n when n > Coq_transl_opts.opt_spec_hyp_size -> false
  | Some _ ->
     let estimate =
       try record.read_with estimates with Not_estimable -> None
     in
     match clauses, estimate with
     | Some allowance, Some (clauses, _) -> clauses <= allowance
     | None, _ | Some _, None -> false

let built record = Option.get (record.read_with formulas)

type layer_record =
  | Alternatives of alternative list
  | Conjuncts of coqterm list

(* [at_below] are the layers attached below the layer's one survivor. *)
type 'n attached = {
  at_layer : 'n layer;
  at_record : layer_record;
  at_parent : 'n attached option;
  mutable at_below : 'n attached list;
}

(* The record of [at] with the layers below it, the stated formulas of the
   layer taken as premises. *)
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

type decision =
  | Full_record of alternative list
  | Common_record of coqterm list
  | No_record

let common_record layer =
  match
    List.filter (fun c -> not (List.mem c layer.ly_stated))
      (common_conjuncts (List.map fst layer.ly_survivors))
  with
  | [] -> None
  | cs -> Some cs

(* The record of a layer before the size and clause allowances: the full
   record where at most [opt_spec_hyp_survivors] constructors survive and
   the layer simplifies the generic inverse (a constructor clashed, the
   family has one constructor, or a survivor [simplifies]); else the common
   conjuncts that the layer does not state, if any. *)
let decide layer =
  let alternatives = List.map fst layer.ly_survivors in
  let survived = List.length alternatives in
  let full =
    { at_layer = layer; at_record = Alternatives alternatives;
      at_parent = None; at_below = [] }
  in
  let constructors = layer.ly_constructors in
  let without_full () =
    match common_record layer with
    | Some cs -> Common_record cs
    | None -> No_record
  in
  if (record_of full).read_with sizes = None then No_record
  else if survived > Coq_transl_opts.opt_spec_hyp_survivors then
    without_full ()
  else if not (constructors > survived || constructors = 1 ||
                 List.exists snd layer.ly_survivors)
  then
    without_full ()
  else
    Full_record alternatives

(* The cover of a family: the patterns at which the generic inverse is
   specialized, the leaves of a tree of index tuples grown from the
   informative index formals by splitting a variable into one child per
   constructor of its type.  The walk reaches the translation through an
   oracle. *)

(* A variable is split only when fewer than [opt_spec_depth] constructor
   layers stand above it, the variables of the root being at layer zero. *)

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

(* [co_split] decides from the declarations, with nothing translated.  The
   work of a child is the term nodes that building it reads (see the
   translation's [cover_split]). *)
type ('n, 'c) cover_oracle = {
  co_targets : 'n -> pat list;
  co_work : 'n -> int;
  co_visit : 'n -> 'c visit;
  co_split : 'n -> string -> 'n child Seq.t option;
}

type 'c leaf = {
  lf_ordinal : int;
  lf_targets : pat list;
  lf_visit : 'c visit option;
}

type 'c cover = { cv_leaves : 'c leaf list }

(* The targets are counted at their unfolding ([unfolded_size]) once per
   branch.  Preparing the equalities and building a node are charged
   elsewhere, the latter as the work of its [child]. *)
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

(* The variables of [targets] that are patterns themselves, left to right,
   each once. *)
let pat_variables targets =
  let rec walk acc p =
    match p with
    | PVar x -> if List.mem x acc then acc else x :: acc
    | PCtor (_, _, fs) -> List.fold_left walk acc fs
    | PStuck _ -> acc
  in
  List.rev (List.fold_left walk [] targets)

(* A node of the walk; [en_charge] is its size and clause estimate. *)
type ('n, 'c) entry = {
  en_node : 'n;
  en_demands : string list;
  en_visit : 'c visit option;
  en_layers : (string * int) list;
  en_charge : int * int;
}

(* The children of a split, or why the first failing one failed. *)
type ('n, 'c) split =
  | Children of ('n, 'c) entry list
  | Unrepresented
  | Unknown_estimate
  | Out_of_work

(* A node is split at its leftmost variable that a survivor demands, that
   is above the depth limit and that [co_split] splits with every child
   represented; a child with an unknown clause estimate makes the node a
   leaf.  A child is built only once its work is charged, and visited only
   once its visit's work is.  The split is atomic: it is admitted where
   every child is visited and the charge of the family, the node's own
   replaced by its children's, is within both allowances; otherwise the
   node is a leaf and the children built are dropped.

   When the work runs out, the node being split and the queue become
   leaves; each of these was visited when its parent's split was admitted,
   so no leaf is partial.  Only the root can be stopped before its visit,
   and it is then the only leaf. *)
let walk_cover ~inverse:(inverse_size, inverse_clauses) oracle root =
  let open Coq_transl_opts in
  let size_allowance =
    saturating_mul opt_spec_family_size_factor inverse_size
  in
  let work = ref 0 in
  (* [cost] charged, if it fits in what is left *)
  let afford cost =
    cost <= opt_spec_cover_work - !work && (work := !work + cost; true)
  in
  let leaves = ref [] in
  let leaf entry =
    leaves :=
      { lf_ordinal = List.length !leaves + 1;
        lf_targets = oracle.co_targets entry.en_node;
        lf_visit = entry.en_visit }
      :: !leaves
  in
  (* a count at the cap is within no allowance *)
  let fits count allowance =
    count < clause_estimate_cap && count <= allowance
  in
  let layer entry x =
    match List.assoc_opt x entry.en_layers with Some l -> l | None -> 0
  in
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
                    en_charge = (v.vs_size, clauses) } :: acc)
                 rest
    in
    next [] children
  in
  (* [(size, clauses)] is the charge of the family *)
  let rec walk (size, clauses) queue =
    match queue with
    | [] -> ()
    | entry :: rest ->
       let stay () = leaf entry; walk (size, clauses) rest in
       let below =
         List.filter
           (fun x ->
              List.mem x entry.en_demands && layer entry x < opt_spec_depth)
           (pat_variables (oracle.co_targets entry.en_node))
       in
       let out_of_work () = List.iter leaf queue in
       (* the split at the first of [ks] that the oracle can split, tried
          while some work is left *)
       let rec attempt clause_allowance ks =
         match ks with
         | [] -> stay ()
         | _ :: _ when !work >= opt_spec_cover_work -> out_of_work ()
         | k :: ks' ->
            match oracle.co_split entry.en_node k with
            | None -> attempt clause_allowance ks'
            | Some children ->
               match split entry k children with
               | Unrepresented -> attempt clause_allowance ks'
               | Out_of_work -> out_of_work ()
               | Unknown_estimate -> stay ()
               | Children children ->
                  let (own_size, own_clauses) = entry.en_charge in
                  let (size', clauses') =
                    List.fold_left
                      (fun (s, c) child ->
                         let (s', c') = child.en_charge in
                         (saturating_add s s', saturating_add c c'))
                      (size - own_size, clauses - own_clauses) children
                  in
                  if fits size' size_allowance &&
                       fits clauses' clause_allowance
                  then walk (size', clauses') (rest @ children)
                  else stay ()
       in
       match below, inverse_clauses with
       | [], _ | _, None -> stay ()
       | _, Some clauses ->
          attempt
            (saturating_mul opt_spec_family_clause_factor clauses) below
  in
  let root_entry demands =
    { en_node = root; en_demands = demands; en_visit = None;
      en_layers =
        List.map (fun x -> (x, 0)) (pat_variables (oracle.co_targets root));
      en_charge = (0, 0) }
  in
  if afford (oracle.co_work root) then
    walk (0, 0) [root_entry (oracle.co_visit root).vs_demands]
  else
    leaf (root_entry []);
  { cv_leaves = List.rev !leaves }

type candidate = {
  cd_variables : formal list;
  cd_eliminated : int;
  cd_solved : int;
  cd_recursive : recursive_entry list;
  cd_states_nothing : bool;
  cd_side : bool;
  cd_rule : coqterm;
}

type side = Antecedent | Consequent

(* Whether [d] is a constructor of an inductive, not a coinductive, type. *)
let finite_ctor d =
  Coq_erasure.finite_inductive (Coq_erasure.ctor_inductive d)

(* The size of the tuple [ps] and the occurrences of its variables, one per
   occurrence.  An opaque part counts one with no occurrence in an
   antecedent, the least a term counts, and gives [None] in a consequent.
   With [rigid], a stuck constant that is a pattern itself counts as a
   variable, its occurrence the term [Const c]. *)
let tuple_measure side ~rigid ps =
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

(* Whether [consequent] has fewer nodes than [antecedent] at every
   substitution for their variables and for the opaque parts of
   [antecedent], the tuples counted by the [Coqterms.term_size] of their
   terms.  A substitution adds the size of its term less one per
   occurrence, so a smaller consequent in which no variable occurs more
   often than in the antecedent stays smaller.  Stuck terms, terms that are
   not first-order and constructors of a coinductive type are opaque:
   the equations of a function can rewrite a stuck term, and an equation
   such as [s = cons a s] is consistent for a coinductive type.  The tuples
   may be of different lengths, as for two families of one mutual block. *)
let measured_descent ~rigid antecedent consequent =
  match
    tuple_measure Antecedent ~rigid antecedent,
    tuple_measure Consequent ~rigid consequent
  with
  | Some (a, xs), Some (c, ys) ->
     let count x zs = List.length (List.filter (( = ) x) zs) in
     c < a && List.for_all (fun y -> count y ys <= count y xs) ys
  | _ -> false

(* Whether [re] is known, at the same parameters, of a finite family, and
   its indices, as [read] gives them, descend from [targets]. *)
let descending ~rigid ~read ~targets re =
  re.re_same_params && Coq_erasure.finite_inductive re.re_family &&
    match Option.bind re.re_indices read with
    | Some indices -> measured_descent ~rigid targets indices
    | None -> false

let emission ~targets c =
  not c.cd_side && (c.cd_eliminated <> 0 || c.cd_solved <> 0) &&
  not c.cd_states_nothing &&
  List.for_all
    (descending ~rigid:false ~read:(fun indices -> Some indices) ~targets)
    c.cd_recursive

(* The first layer's full record is the fact where it is within the
   allowances, else its common conjuncts where they are.

   Below a full record of one survivor, the chain visits, breadth-first,
   the recursive entries of that survivor that descend from the layer's
   targets as [emission] asks of a rule, with two differences: a stuck
   constant, a hypothesis, counts as a variable, and both tuples are
   compared at their unfolding by the replacements of [local_eqs], so that
   a layer matched through a replacement descends from what it exposes.
   Nothing instantiates the constants of a chain, so the unfolded size of
   the targets strictly decreases along it.  An equality that only this
   measure reads is not among the fact's equalities, which are those that
   the trials of its layers consulted.

   A layer below the first stands inside the witnesses of the one
   alternative of each layer above it, after its conjuncts, so these hold
   there and count as stated.  A layer with a record is attached there as
   one more conjunct, and one with no survivor makes the whole fact
   [$False].  The walk stops at [opt_spec_hyp_layers] layers, where [offer]
   refuses a layer, and where a layer would take the fact over an
   allowance; that layer is left out, so a fact is never partial. *)
let local_fact ~inverse_clauses ~local_eqs offer root =
  let open Coq_transl_opts in
  let measured =
    measured
      ~clauses:
        (Option.map
           (fun clauses ->
              min opt_spec_hyp_clause_cap
                (saturating_mul opt_spec_hyp_clause_factor clauses))
           inverse_clauses)
  in
  let chain fact layers =
    { lc_fact = fact; lc_layers = layers;
      lc_equalities =
        consulted_equalities (List.concat_map (fun l -> l.ly_used) layers) }
  in
  let no_fact = chain None [] in
  let at_root record =
    { at_layer = root; at_record = record; at_parent = None; at_below = [] }
  in
  let common_fact cs =
    let record = record_of (at_root (Conjuncts cs)) in
    if measured record then chain (Some (built record)) [root]
    else no_fact
  in
  let unfolded_sizes ps =
    List.fold_left (fun n p -> saturating_add n (unfolded_size local_eqs p))
      0 ps
  in
  (* The measure of a consequent is at least its unfolded size, and that of
     an antecedent less than twice its unfolded size, so indices of at
     least twice the unfolded size of the targets do not descend and are
     not unfolded. *)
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
            if descending ~rigid:true ~read ~targets re then Some (at, re)
            else None)
         alt.alt_recursive
    | Alternatives _ | Conjuncts _ -> []
  in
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
  match decide root with
  | No_record -> no_fact
  | Common_record cs -> common_fact cs
  | Full_record alternatives ->
     let top = at_root (Alternatives alternatives) in
     let whole = record_of top in
     (* [attached] is the latest first *)
     let rec walk attached queue =
       let finish () =
         chain (Some (built whole)) (List.rev attached)
       in
       match queue with
       | [] -> finish ()
       | _ :: _ when List.length attached >= opt_spec_hyp_layers -> finish ()
       | (parent, re) :: rest ->
          match offer parent.at_layer.ly_node re with
          | Refused -> finish ()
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
             let attach record =
               let at = below record in
               let before = parent.at_below in
               parent.at_below <- before @ [at];
               if measured whole then
                 walk (layer :: attached) (rest @ descent at)
               else begin
                 parent.at_below <- before;
                 finish ()
               end
             in
             match decide layer with
             | No_record -> walk attached rest
             | Full_record [] ->
                let falsity =
                  { read_with =
                      (fun alg -> Some (alg.as_conjunct (Const "$False"))) }
                in
                if measured falsity then
                  chain (Some (built falsity))
                    (path (below (Alternatives [])))
                else finish ()
             | Full_record alternatives -> attach (Alternatives alternatives)
             | Common_record cs -> attach (Conjuncts cs)
     in
     if measured whole then walk [root] (descent top)
     else
       match common_record root with
       | Some cs -> common_fact cs
       | None -> no_fact

(* [x] without the prefix [var_] and then without a suffix [_<digits>], as
   [refresh_varname] adds them *)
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

(* every variable name, bound or free, replaced by [rename] of it *)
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

(* Each name gets one fresh name drawn from its [name_stem], the same at
   every occurrence in the cover. *)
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
  { cv_leaves =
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
