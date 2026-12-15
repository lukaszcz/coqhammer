(* Patterns of constructor indices, the template of a family's inverse and the
   index matcher *)

open Hammer_lib
open Coqterms

(* The translation of an application drops a proof argument that it
   converts to [$Proof], such as a variable, and keeps one that is a
   constant or a lemma application; an application with a proof argument
   that the translation keeps is a [PStuck].  A constructor of a coinductive
   type is a [PCtor] too, so a caller that needs a well-founded order on
   patterns must ask for the inductive's finiteness. *)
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

(* The translated terms in a pattern, the parameters of a [PCtor] and the
   term of a [PStuck], are first-order: they bind no variable.  [subst_pat]
   relies on it, as do the syntactic comparisons of [match_indices]:
   [substvar] renames the binders of a term it substitutes in, which would
   make the result differ from the same term written elsewhere. *)

(* [subst_pat y p q] replaces the field [y] by the pattern [p] in [q]: a
   [PVar y] by [p] itself, and an occurrence of [y] in a translated term (a
   parameter or a stuck term) by [term_of_pat p], with [substvar].  It is how
   a solution of the matcher is applied to a pattern. *)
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

(* An occurrence of the inductive's mutual block in a branch: a field or a
   payload whose type, as the telescope declares it, names a family of the
   block, or whose translated guard is the typing atom of one, or its
   translated proposition the atom of one.

   The occurrence is known where its translation is that atom, the declared
   type is an application of the atom's family, and the retained arguments
   of the atom are attributed to the arguments of the declared type by
   their count: where every proof argument is dropped, or every one kept
   (see [PCtor]).  [re_indices] are then the index patterns, read off the
   arguments of the atom.  It is one that nothing is known of, with
   [re_indices = None] and [re_same_params = false], where a proof argument
   that the translation keeps stands among the arguments beside one that it
   drops, so that the retained arguments cannot be attributed; where the
   declared type is not an application of the family of the atom, such as a
   [let] that the translation turned into the atom; where it is not decided
   which of the arguments are informative; and where the translation is no
   such atom: the family is under a binder ([forall y, R y x -> accn R y],
   [nat -> fan A n]), nested in another type ([list rose]), the argument of
   a definition ([id (evi n)]), in a type that the translation lifts
   ([forall k, fan A k], whose guard is the typing atom of a lifted type)
   or in a guard that it expands, or a cast payload ([(evc n : Prop)]).  A
   caller that needs the indices treats such an occurrence as one it knows
   nothing of.

   The occurrence is at the same parameters ([re_same_params]) when it is
   known and its parameter arguments are, position by position, the
   parameters of the branch's own family instance, syntactically up to the
   names of bound variables, as the telescope and the constructor's
   conclusion state them at the instance of the template: the formals of
   the declaration's parameters, or the actual parameters of a template at
   actual parameters.  A proof argument is
   compared as any other, whether the translation drops it or keeps it,
   since a proof that it keeps stands in the spine.  A sibling in the
   mutual block has as many parameters as the family, and an occurrence of
   a sibling is at the same parameters when its parameters are those of the
   instance: the template of the sibling at that instance is the one that
   applies to it.  A non-uniform parameter at another argument, as
   [nest (A * A)] in a branch of [nest A], is not at the same parameters.

   The declared type is read as it stands, outside the types of the proofs
   that replace its proof variables, which the translation erases; nothing
   is unfolded.  So an occurrence that only the unfolding of a definition
   whose name is no family of the block shows is not seen; a declaration
   that Rocq admits has none, since a definition is declared before the
   block and its value cannot name a family of it.  What is not seen bears
   on the termination of proof search only, never on soundness: a rule
   that states an occurrence is a consequence of the generic inverse
   whatever the occurrence.  A coinductive family has its entries too, so
   a caller that needs well-foundedness must ask for the inductive's
   finiteness. *)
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

(* The pieces of a branch can mention the informative index formals of its
   template, though no index of a constructor does.  The translation applies
   a lifted symbol, such as the [$_lam_] of an abstraction or the [$_type_]
   of a product, to each variable of the context that its term mentions or
   that the type of a later variable of the context mentions
   ([Coqterms.get_fvars]).  A branch is translated in the context of the
   template's variables, and the type of the subject mentions every formal,
   so a lifted symbol of a guard, a payload, an index or the spine is
   applied to the informative index formals whether its term uses them or
   not.  So the index of [fnd : forall f, fni f -> fni (fun x => S (f x))]
   is [PStuck($_lam_ @ i @ f)] at the formal [i], and a field of type
   [forall m, m < n -> nat] has the guard [$HasType(y, $_type_ @ i @ n)].
   The formulas are sound: the axioms of a lifted symbol quantify over
   every argument.  The subject itself occurs in no piece, since no term of
   a branch and no type of a field mentions it, and neither does a proof
   formal, which the translation drops from every application.  A formula
   assembled from a branch at targets other than the formals, by
   [match_indices], [alternative] and [rule], has the formals free in it
   unless the targets are put in their place in every piece first
   ([branch_at_targets]). *)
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

(* [refresh_template tm] is [tm] with fresh names for its binders: the
   parameters, the index formals, the subject and the fields of every branch,
   drawn with [refresh_varname] in that order.  The names are replaced
   consistently by one simultaneous [dsubst] in the guards, the payloads, the
   spines, the atom and the terms of the patterns, which also refreshes the
   binders it meets inside them, as [substvar] does; the translated terms of
   the patterns are first-order, so there it only renames.  A name that the
   template does not bind, such as a variable of the context of a template at
   actual parameters, is left as it is.  A template is used as built once,
   and every further formula takes it through this function, so that no two
   formulas share a binder name. *)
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

(* [branch_at_targets tm ~targets br] is the branch [br] of the template
   [tm] with the targets in the place of the informative index formals of
   [tm], one target per formal, in order.  The terms of the targets, by
   [term_of_pat], are substituted for the formals in the guards, the
   payloads and the spine, all at once, by [dsubst], which avoids capture
   by renaming every binder of a term it substitutes in; and the targets
   are substituted for the formals in the index patterns and in the
   patterns of the recursive entries, as [subst_pat] substitutes, all at
   once.  A term that mentions no formal is left as it is.  The names of
   the fields are kept, in the telescope and in the recursive entries.  A
   caller that matches [br] at targets of its own
   ([match_indices]) and assembles the alternative ([alternative]) takes
   the branch through this function first, so that no formal is free in
   the formula ([template]).  The parameter formals of [tm] are kept: a
   caller that puts the template at parameters of other names, as at a node
   of a cover, takes it through [template_at_targets].

   Inputs.  There is one target per informative index formal, and no field
   of [br] occurs free in a target, as [match_indices] requires.  Both are
   checked, and a violation raises [Hammer_errors.HammerError].

   The atom of the family at the targets is the caller's, which [rule]
   takes apart from the alternatives: a branch holds no atom, and the atom
   that a rule states is not always the template's, as the typing atom of a
   hypothesis, translated as it stands, is not; [tm.tm_atom] at the targets
   is the same substitution applied to it.  The subject of [tm] occurs in
   no piece of a branch ([template]), and the caller names its own subject
   to [alternative]. *)
let branch_at_targets tm ~targets br =
  let params = List.map formal_name tm.tm_params in
  branch_at
    (instance_substitution tm ~params ~targets br.br_ctor)
    ~names:[] ~targets br

(* [template_at_targets tm ~params ~variables ~targets] is the template
   [tm] at a node of its own: at the parameters [params], one name per
   parameter formal of [tm], in order, and at the targets, one per
   informative index formal, over the variables [variables], whatever names
   [tm] binds.  The names of [params] and the terms of the targets are
   substituted for the parameter formals and the informative index formals
   all at once, by the substitution of [branch_at_targets]: in the guards
   and the premises of the parameter formals, which take the names of
   [params], in the premises of the proof formals, in the atom and in every
   branch.  The informative index formals are replaced by [variables],
   given with what the caller states of them, and the proof formals follow
   them; the subject is kept.  So the antecedent and the atom of a rule at
   the node are read off the result as the generic inverse reads them off
   [tm], and a rule assembled from it binds every variable it mentions where
   the guards of [variables] mention only the names of [params] and of
   [variables], and the targets only those of [variables], as the node's
   own do.

   Inputs.  There is one name per parameter formal and one target per
   informative index formal; no field of a branch occurs in a target; and
   no field is named as one of [params] or of [variables], which the
   substitution would otherwise confuse with it.  Each is checked, and a
   violation raises [Hammer_errors.HammerError]. *)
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

(* The pattern in the form of the diagnostics: [PVar x], [PCtor(d; q1, ...;
   f1, ...)] with the fields printed in turn, and [PStuck(t)], the terms as
   [string_of_coqterm] prints them. *)
let rec string_of_pat p =
  match p with
  | PVar x -> "PVar " ^ x
  | PCtor (d, qs, fs) ->
     "PCtor(" ^ d ^ "; " ^ String.concat ", " (List.map string_of_coqterm qs)
     ^ "; " ^ String.concat ", " (List.map string_of_pat fs) ^ ")"
  | PStuck t -> "PStuck(" ^ string_of_coqterm t ^ ")"

(* The value at which the counts of [clause_estimate] saturate: [max_int / 4].
   A count at the cap stands for every count from the cap up. *)
let clause_estimate_cap = max_int / 4

(* The sum and the product of two counts from zero to the cap, saturating
   at the cap: a sum or a product whose value exceeds the cap is the cap,
   and a product is checked against the cap before it is computed, so
   neither overflows: a sum of two is below [max_int].  A product with zero
   is zero. *)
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

(* [prepare_local_equalities eqs] prepares the unconditional equalities
   [eqs], [(name, lhs, rhs)] in the order of the caller: the terms of their
   sides, the replacement of each stuck term that has one, as the matcher
   states it below, the equality of each pair of terms, and the unfolded
   size of each stuck term that has a replacement, each looked up by term
   in a hash table.  The replacement of a term is given by the first
   equality between it and a constructor, whichever the side, and is
   dropped where it can lead back to the term; the equality of two terms
   is the first whose sides they are, in either orientation.  The cycles
   are found by a search from each term that has a replacement, which
   visits each stuck term once, so the whole is at most quadratic in the
   total size of their sides.  The fields of a
   branch are not known here; [match_indices] checks the sides of an
   equality it consults. *)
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

(* [unfolded_size eqs p] is the number of nodes of the pattern [p] at its
   unfolding by the replacements of [eqs]: a variable is one node, a
   constructor one besides its parameters, counted by [size], and its
   fields, a stuck term that has a replacement the unfolded size of its
   replacement, and any other stuck term its [size].  The unfolding is
   finite, since no replacement leads back to the term it replaces, and
   the unfolded size of each stuck term is computed once, when [eqs] is
   prepared; a shared unfolding, such as that of [k1] with [k1 = (k2,
   k2)], [k2 = (k3, k3)], ..., grows exponentially, so the counts saturate
   at [clause_estimate_cap].  With [no_local_equalities] it is the size of
   [p] as written. *)
let unfolded_size eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded
    (sizes ~stuck:term_size) p

(* [unfolded_pattern eqs p] is the pattern [p] at the unfolding that
   [unfolded_size] counts: each stuck term that is a pattern itself and has
   a replacement replaced by its replacement, recursively, in a field of a
   constructor too, and every other stuck term, those inside a translated
   term included, as it is.  The two are one traversal, so below the cap
   [unfolded_size no_local_equalities] of the result, its size as written,
   is [unfolded_size eqs p].  The unfolding of a
   stuck term is built once, at its first use, and shared by its later
   uses, so a caller unfolds only a pattern whose unfolded size it has
   charged: a walk of the result visits it whole. *)
let unfolded_pattern eqs p =
  read_unfolded eqs.eqs_replacements eqs.eqs_unfolded_patterns patterns p

type outcome =
  | Clash
  | Match of (string * pat) list * (pat * pat) list

type used = { local_eqs : string list }

(* [match_indices ~ctor_inductive ~local_eqs ~targets br]
   compares the targets with [br.br_indices], position by position from the
   left.

   Inputs.  There is one target per index.  The fields of [br] are the names
   of its [Field] items, and they are fresh: none occurs free in a target or
   in a side of a local equality.  The targets are checked on every call,
   and the two sides of a local equality each time the matcher consults it,
   for a replacement or for an identification of parameters; a violation
   raises [Hammer_errors.HammerError].  An equality that is not consulted
   is not read.  A [PVar] on the pattern side that is not a field is rigid,
   as the targets are, and a pattern may mention a variable of a target, as
   the pieces of a template mention its index formals ([template]).  The
   caller reads the callbacks from the declarations: [ctor_inductive d] is
   the inductive of the constructor [d], and must answer for every
   constructor name in the targets, the patterns and the local equalities.
   [local_eqs] are unconditional equalities [(name, lhs, rhs)], prepared
   ([prepare_local_equalities]).

   Rules.  At a pair (target, pattern):

   - a pattern equal to its target is deleted; two patterns of one shape are
     compared as patterns, a constructor or a variable against a stuck term
     by their terms;
   - a pattern [PVar y] of a field solves [y := target], unconditionally;
   - two constructors of one inductive, as [ctor_inductive] reads it, clash
     if they differ.  Equal constructors are decomposed, their fields
     compared pairwise in place of the pair, when they have as many fields
     and each pair of their parameters is either syntactically equal or the
     two sides, in either orientation, of a local equality.  Otherwise the
     pair is a residual: equality of parameters is never inferred from
     equality of the constructor terms;
   - a stuck target against a constructor pattern is replaced by a
     constructor that a local equality gives it, if there is one;
   - a pair whose pattern side holds no field compares two rigid patterns,
     and the rules apply to it up to orientation: a constructor target
     against a variable or a stuck pattern is the pair with its sides
     exchanged, so that the rule above applies to a stuck pattern;
   - any other pair is a residual, including a rigid variable against a
     constructor and two constructors of different inductives.

   Replacements.  A stuck term is replaced by the constructor of the first
   local equality between its term and a constructor, whichever the side.
   This applies to every stuck term that is a side of a supplied equality,
   so the caller chooses which ones the matcher may use.  A stuck term that
   its replacement holds again, directly or through the replacements of the
   stuck terms in it, is not replaced: such an equality is contradictory for
   data inductives, and replacing along it would not end.

   Solutions.  Each solution is applied with [subst_pat] to the pairs not
   yet compared and to the residuals.  A residual it changes is compared
   again right after it, before the pairs not yet compared; a residual it
   leaves alone stays as it is.  A solution holds no field, so the
   solutions may be applied in any order.

   Pairs met again.  A pair equal to one compared before is dropped without
   a comparison: its clash is flagged, its equalities are recorded and its
   residuals are kept already.  So each residual is kept once: [(n, n, n)]
   at [(i, j, j)] solves [n := i] and leaves [j = i].

   Orientation and order.  A residual is the pair that is kept, as
   [(target, pattern)], and a pair with its sides exchanged is kept so: a
   constructor stands second against a variable or a stuck term that holds
   no field, as in [k = d(...)].  Two variables, two stuck terms, a variable
   and a stuck term, or two constructors keep the orientation of their
   pair: [(n, n)] at [(i, j)] solves [n := i] and leaves [j = i].  The
   solutions are in solving order, and the residuals in the order of their
   last comparison.

   Local equalities.  [used.local_eqs] holds each equality that replaced a
   stuck term or identified the parameters of a decomposed pair, in the
   order of first use and once; one met by a parameter identification that
   ends in a residual is not recorded.  The walk goes on past a clash, so a
   trial that clashes records every equality that the whole walk uses.

   Order of the positions.  Permuting the positions, by one permutation of
   the targets and the indices, changes the result in the order of the
   lists, in the orientation of residuals, and in the solution of a field
   that more than one target meets as a bare variable: the first of them
   solves it, and each of the others is compared with that one.  Where no
   field meets more than two targets, the two results use the same
   equalities and agree on a clash, and their equations, the solutions and
   the residuals, imply each other together with those equalities.  Where
   a field meets three or more, only the comparisons with the first are
   made, so the outcome can depend on which comes first: with [e : k = O],
   [(n, n, n)] at [(k, k', S m)] clashes through [e], and at
   [(k', k, S m)] leaves [k = k'] and [k' = S m].  Comparing the targets
   pairwise would be a search.

   Bound.  The matcher performs no reduction and no search, and it compares
   each pair at most once.  A pair whose sides are exchanged holds no
   field, nor does any pair it leads to, so a solution is a sub-pattern of
   a target or of a side of a local equality.  The sides of the pairs met
   are sub-patterns of the targets, of the sides of the local equalities,
   and of the indices with the solutions found so far substituted: a
   decomposition steps into fields, an exchange swaps the sides, a
   replacement gives a side of a local equality, and a solution substitutes
   in the pattern sides.  With [f] fields there are at most [s] such
   sub-patterns, [s] the number of nodes of the targets and of the sides of
   the local equalities plus [f + 1] times that of the indices, so at most
   [s * s] comparisons, however long the chains of replacements.  A
   comparison pushes at most as many pairs as a constructor has fields, and
   a solution pushes again at most the residuals, so the pairs met are
   polynomially many too.  A side of a pair is no larger than a target, a
   side of a local equality, or an index with each field replaced by the
   largest of these.  A step walks its pair for the identity test, once
   more per pair compared that shares its hash, and once per field; a
   replacement and an identification of parameters look a term or a pair
   up in a table of [local_eqs] and walk the sides of the equality found
   once per field, so no step depends on the number of local equalities.
   A solution walks the pairs and residuals it is substituted in.  So the
   whole is polynomial in the inputs. *)
let match_indices ~ctor_inductive ~local_eqs ~targets br =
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
     pair and the inputs: its clash is flagged, its equalities recorded and
     its residuals kept, and comparing it again would repeat just these.
     Without the rule on cycles there would be no measure, and a pair could
     be met again inside its own comparison.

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
   { local_eqs = List.rev !consulted })

(* The names of the local equalities that the trials [used] consulted, those
   that clash included, sorted by [String.compare] and each once: the
   equalities that a fact drawn from those trials rests on. *)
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

(* [alternative ~subject br solved residual] is the alternative of the branch
   [br] at the match [Match (solved, residual)] of [match_indices], with
   [subject] the variable of the inhabitant of a data family.  The terms of
   the solutions, by [term_of_pat], are substituted for the solved fields in
   the guards, the payloads and the spine, all at once, by [dsubst], which
   avoids capture by renaming every binder of a term it substitutes in; a
   term that mentions no solved field is left as it is.  Each unsolved field
   is a witness, in telescope order, followed by its guard; a solved field
   has no witness, and its guard, at its solution, stands in its place.  A
   payload is a conjunct in its place.  The equations are the residuals,
   [term_of_pat target = term_of_pat pattern], in the reverse of their order
   in [residual], and then, with a subject, the equation of the subject with
   the spine.  A conjunct that the substitution turns into an equation of
   two equal terms is dropped, and so is a residual of two equal terms.  The
   same witnesses serve all conjuncts.  The recursive entries are those of
   [br] with the solutions substituted in their index patterns, as
   [subst_pat] substitutes, all at once, and in the terms of the patterns by
   the substitution of the guards.  The residuals are taken as given,
   with no substitution.  As [match_indices] gives them, a solution holds no
   field and the residuals are at the solution: a solution that mentions a
   field of [br], which a witness would capture, and a residual that
   mentions a solved field, which would stay free, raise
   [Hammer_errors.HammerError].

   The match that states every index equation, [Match ([], List.combine
   targets br.br_indices)], gives the alternative of the unsimplified
   inverse: the equations of the last position first.  At the index formals
   of a template, distinct rigid variables, [match_indices] solves a bare
   field by the formal of its first position and keeps every other pair as
   a residual.  A pattern can mention the formals inside its translated
   terms ([template]), but none is a bare formal, and the matcher compares
   a translated term only as a whole, with the term of the other side, so
   a formal inside a pattern changes no step.  Where nothing is solved, it
   gives that match, its residuals in the order of the positions, and its
   alternative is that one.  A branch with a subject and no spine has no
   equation of the subject; one with a spine and no subject raises
   [Hammer_errors.HammerError]. *)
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

(* The formula of an alternative: the links nested to the right, a witness
   [? [y : $Any]: f] over what follows it and a conjunct [c & f], over the
   conjunction of the equations nested to the right, or [$True] when there
   is none. *)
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

(* The conjuncts common to all of [alternatives], links and equations, that
   mention no witness of any of them, in their order in the first, each
   once; none for no alternative.  Such a conjunct holds in every
   alternative whatever its witnesses, so it holds wherever one of them
   does. *)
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

(* The [common_conjuncts] of [alternatives], and none for fewer than two:
   the conjuncts that may stand outside their disjunction. *)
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

(* [pattern_consequent ~premises alternatives] is the consequent of a rule
   at a pattern over [alternatives], whose antecedent states [premises], or
   [Negation] with no alternative.  The conjuncts of the alternatives,
   links and equations, that are among [premises] are removed from them,
   every occurrence, since the antecedent states them; then their
   [shared_conjuncts] are removed from each, every occurrence, and
   conjoined before their disjunction, [c1 & ... & (a1 | ... | an)].  An
   alternative states its links and its equations without the [$True] of
   [formula_of_alternative]: a witness over nothing left states nothing,
   and so does an alternative with nothing left.  Where one alternative
   states nothing, the disjunction holds and is left out: the consequent is
   the shared conjuncts alone, or [Nothing] where there is none. *)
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

(* Two measures of a first-order formula as the translation builds it
   ([Coqterms.is_fol]), by which the size of optional output can be set
   beside that of a family's generic inverse: the connectives are the
   applications of the constants [&], [|], [=>], [<=>] to two formulas and
   of [~] to one, a quantifier is a [Quant] over a binder of type [$Any],
   and an equation is an [Equal] of two terms. *)

(* [size fm] is the number of nodes of the tree of [fm], formula and terms,
   as [Coqterms.term_size] counts them: each constructor of [coqterm] counts
   one.  So an atom [p(x, y)], [App (App (Const p, x), y)], counts five, a
   binary connective three besides its two formulas, its two applications
   and its constant, a negation two, a quantifier two, itself and its type
   [$Any], and an equation one besides its terms.  A subterm shared
   physically counts at each of its occurrences, as in the printed formula.
   The time is linear in the result, so the count does not overflow within
   any time a translation can take. *)
let size = term_size

type polarity = Positive | Negative

let conjoin (c, l) (d, m) = (saturating_add c d, saturating_add l m)

let disjoin (c, l) (d, m) =
  (saturating_mul c d,
   saturating_add (saturating_mul d l) (saturating_mul c m))

exception Not_estimable

(* [clause_estimate polarity fm] estimates the clauses and the literal
   occurrences of the clausal normal form of [fm] asserted ([Positive]) or
   denied ([Negative]), as the pair [(clauses, literals)], by distributing
   disjunction over conjunction in the negation normal form of [fm] with
   its quantifiers dropped, which Skolemization leaves as it is: the number
   of clauses of that conjunctive normal form, before any simplification or
   any definition a clausifier might introduce, and the number of literals
   in them.

   The estimate is computed on the formula as it stands, in one walk that
   gives each subformula its estimates in both polarities: the negation
   normal form is never built.  At polarity [Positive]:
   - a literal is [(1, 1)]: an atom, an equation, and their negations.  An
     atom is any term at the position of a formula that is not a
     connective, a quantifier or an equation: a variable, a constant, or an
     application of a variable or of such a constant, its arguments not
     looked at.  [$True] and [$False] are atoms too: the TPTP writer prints
     them as the atoms [p($True)] and [p($False)], which the axioms
     [_HAMMER_COQ_TRUE] and [_HAMMER_COQ_FALSE] decide, so a clausifier
     keeps them as literals and leaves their deletion to the prover.  An
     application of [=] to three arguments, a type and two terms, is an
     atom as well: an equality that stands as a term and is applied, as
     where a template puts [eq A] for a parameter [R] of the family and a
     field states [R x y], which no equation of the translation replaces
     and which the TPTP writer prints as the atom of [=] at three
     arguments;
   - a conjunction adds: [(c, L) & (d, M)] is [(c + d, L + M)];
   - a disjunction multiplies, each clause of one side joined with each of
     the other: [(c, L) | (d, M)] is [(c * d, d * L + c * M)];
   - [a => b] is [~a | b], and [a <=> b] the conjunction of its two
     implications, [(~a | b) & (~b | a)];
   - [~a] is [a] at the other polarity, and a quantifier is its body.
   At [Negative], [~(a & b)] is [~a | ~b], [~(a | b)] is [~a & ~b], [~(a =>
   b)] is [a & ~b], and [~(a <=> b)] is [(a | b) & (~a | ~b)]: one side or
   the other holds, and not both.  It is that conjunction, not the
   disjunction [(a & ~b) | (~a & b)] equivalent to it, since distributing
   the disjunction would count clauses that hold an atom with its negation,
   such as [a | ~a] and [~b | b].  So each subformula is estimated once per
   polarity, and the time is linear in the number of connectives and
   quantifiers of [fm], however deeply its equivalences are nested.  The
   terms of an atom or of an equation and the type of a bound variable are
   not walked.

   Both counts saturate at [clause_estimate_cap]: a sum or a product whose
   value exceeds the cap is the cap, and a product is checked against the
   cap before it is computed, so no count overflows.  Every count is at
   least one, since every formula has a clause and a literal, and a count
   at the cap stays there under any connective.

   [None] where [fm] is not a formula of the language above, which a
   caller must not bound by an estimate: a [Lam], [Case], [Fix], [Let],
   [Cast], [Prod], [IndType] or sort at the position of a formula, which
   [Coqterms.is_fol] rejects; an application whose head is not a variable
   or a constant, which the TPTP writer cannot print as an atom; a logical
   constant, [&], [|], [=>], [<=>], [~], [!], [?] or [=], other than at the
   head of a connective above or of the application of [=] above, such as
   a connective applied to one argument or standing alone.

   The recursion is as deep as the connectives and quantifiers of [fm] are
   nested: one frame per level, as the TPTP writer takes to print it. *)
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

(* The local fact of a hypothesis [h : I p u] of the goal's context: the
   inverse of [I] at the actual parameters [p] and indices [u], stated of [h]
   as a closed formula with no antecedent.  The translation matches each
   branch of the template of [I] at [p] at the patterns of [u] with
   [match_indices], with the unconditional equalities of the context as the
   local equalities, and takes the alternative of each survivor with the
   subject [h] ([alternative]); what is decided from there is below.

   [simplifies ~targets br solved residual] is whether the match [Match
   (solved, residual)] of the branch [br] at [targets] states the branch in
   fewer terms than the generic branch at the same indices before root
   simplification, the match [Match ([], List.combine targets
   br.br_indices)]: it solves a field, which the generic branch states as a
   witness, or it leaves fewer residual equations of two different terms
   than the generic branch has pairs of a target and an index of two
   different terms.  An equation of two equal terms states nothing, and is
   counted on neither side. *)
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

(* A record of a local fact, by how it is read with an assembly: [None]
   where it states nothing. *)
type record = { read_with : 'a. 'a assembly -> 'a option }

(* Whether [record] states something and is within [limits], measured from
   its conjuncts before it is built. *)
let measured limits record =
  match record.read_with sizes with
  | None -> false
  | Some n when n > limits.ll_size -> false
  | Some _ ->
     let estimate =
       try record.read_with estimates with Not_estimable -> None
     in
     match limits.ll_clauses, estimate with
     | Some allowance, Some (clauses, _) ->
        clauses <= allowance && clauses < clause_estimate_cap
     | None, _ | Some _, None -> false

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
   survivors; the conjuncts common to them that the layer does not state;
   or neither. *)
type decision =
  | Full_record of alternative list
  | Common_record of coqterm list
  | No_record

(* The common conjuncts of [layer] that it does not state, [None] where
   there is none. *)
let common_record layer =
  match
    List.filter (fun c -> not (List.mem c layer.ly_stated))
      (common_conjuncts (List.map fst layer.ly_survivors))
  with
  | [] -> None
  | cs -> Some cs

let decide limits layer =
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
  else if survived > limits.ll_survivors then without_full ()
  else if not (constructors > survived || constructors = 1 ||
                 List.exists snd layer.ly_survivors)
  then
    without_full ()
  else
    Full_record alternatives

(* The cover of a family: the patterns at which the generic inverse is
   specialized, the leaves of a tree of index tuples grown from the tuple of
   the informative index formals, the root, by splitting a variable of a
   tuple into one child per constructor of its type.  The walk below is
   independent of the translation, which it reaches through an oracle: what
   a node is, its targets, how much work its visit is, its visit, and the
   children of a split at a variable, each with how much work building it
   is. *)

(* The bounds of a walk: a variable is split only when fewer than
   [lm_depth] constructor layers stand above it along its index path, the
   variables of the root at layer zero and the fields of a split one layer
   below the variable split; the charge of the family is within [lm_size]
   in size and [lm_clauses] in clauses, [None] where the clause allowance
   is unknown, which admits no split; and the work of the walk is within
   [lm_work]. *)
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

(* The translation's side of a walk over nodes ['n] with candidates ['c].
   [co_targets n] are the target patterns of [n], one per informative index
   position; its variables are those of [pat_variables] below.
   [co_work n] is the work of visiting [n], counted without building
   anything ([visit_work]); [co_visit n] builds its candidate.
   [co_split n k] is [None] where [k] is not at a stable data position of a
   type that can be split, which the declarations decide, with nothing
   classified or translated; otherwise the children of [n] at [k], one per
   constructor of [k]'s type in declaration order, their targets those of
   [n] with [k] replaced by the constructor over fresh variables, each with
   its work and its builder ([child]).  The sequence is lazy: the work of a
   child is counted, and the child built, only when the walk comes to it.
   The work of a child is the term nodes that building it reads: the
   declared type of its constructor, the parameters of [k]'s type and the
   types of the variables of [n] that the split rewrites (the
   translation's [cover_split] says which). *)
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

(* [visit_work tm ~local_eqs ~targets] is the work of matching every branch
   of [tm] at [targets] with the local equalities [local_eqs]
   ([match_indices]) and assembling its alternative, in visited term nodes:
   the nodes of the atom of [tm], and for each branch the nodes of the
   targets at their unfolding by the replacements of [local_eqs]
   ([unfolded_size]), and those of its pieces, the guards, the payloads,
   the index patterns and the spine.  An equality that no target reaches
   adds nothing; reading and preparing the equalities is the caller's
   work.  A pattern counts its nodes as the term it stands for, a variable
   one and a constructor one besides its parameters and fields; the terms
   are counted by [size].  The counts saturate at [clause_estimate_cap].
   It walks the pieces and allocates nothing.  The work of building a
   node, its constructor terms and the guards of its variables, is not part
   of it: that is the work of the child ([child]), charged before it is
   built. *)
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

(* [walk_cover limits oracle root] is the cover grown from the node
   [root], walked breadth-first.  Each node is visited once, after its work
   is charged: the root first, and the children of a split each in turn.  A
   node taken from the queue is split at the leftmost of its variables
   ([pat_variables]) that a survivor of its visit demands, that is above
   the depth limit and that [co_split] splits, every child of it
   represented.  Only the variables above the depth limit are offered to
   [co_split], and none where there is no clause allowance.  The children
   are taken in turn: each is built once its work ([child]) is charged,
   and visited once the work of its visit is.  A child that is not
   represented ends the split, and the next variable is tried; a child
   with an unknown clause estimate ends it too, and the node is a leaf.
   The split is atomic: it is admitted where
   its children are all visited and the charge of the family, that of the
   node split taken out and those of the children put in, is within both
   allowances; a count is within an allowance when it is at most the
   allowance and below the cap of [clause_estimate], since a count at the
   cap stands for any count from it up.  An admitted split puts the
   children at the end of the queue; otherwise the node is a leaf, and so
   is a node with nothing to split, and the children built are dropped.
   The charge of a node is the size and the clause estimate of its
   candidate; the root has no candidate and no charge.

   Where the work of a child or of a visit does not fit in what is left of
   [lm_work], or no work is left when a variable is to be offered to
   [co_split], the walk stops: the node being split and every node in the
   queue are leaves, in queue order, and the children of that split that
   were built are dropped.  A node in the queue was visited when the split
   that made it was considered, so it keeps that visit.  The one node that
   the work can stop before its visit is the root, which is then the only
   leaf, with no candidate.  So every leaf but the root has the visit that
   its parent's split made, and no leaf is partial.  The ordinals are given
   as the nodes become leaves, in breadth-first order.  Without
   [lm_clauses] no split is made. *)
let walk_cover limits oracle root =
  let work = ref 0 in
  (* [cost] charged, if it fits in what is left; nothing that it pays for
     is built before *)
  let afford cost =
    cost <= limits.lm_work - !work && (work := !work + cost; true)
  in
  let leaves = ref [] in
  let leaf entry =
    leaves :=
      { lf_ordinal = List.length !leaves + 1;
        lf_targets = oracle.co_targets entry.en_node;
        lf_visit = entry.en_visit }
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
              List.mem x entry.en_demands && layer entry x < limits.lm_depth)
           (pat_variables (oracle.co_targets entry.en_node))
       in
       let out_of_work () = List.iter leaf queue in
       (* the split at the first of [ks] that the oracle can split, tried
          while some work is left *)
       let rec attempt clause_allowance ks =
         match ks with
         | [] -> stay ()
         | _ :: _ when !work >= limits.lm_work -> out_of_work ()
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
                  if fits size' limits.lm_size &&
                       fits clauses' clause_allowance
                  then walk (size', clauses') (rest @ children)
                  else stay ()
       in
       match below, limits.lm_clauses with
       | [], _ | _, None -> stay ()
       | _, Some clause_allowance -> attempt clause_allowance below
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

(* [measured_descent ~rigid ~finite_ctor antecedent consequent] is whether
   the index tuple [consequent] is smaller than the tuple [antecedent] at
   every instance, with [rigid] a stuck constant counted as a variable
   ([tuple_measure]):
   for every substitution of terms for the variables of the two tuples, and
   every term in the place of each part of [antecedent] that is weighed as
   opaque below, the instance of [consequent] has fewer nodes than that of
   [antecedent], each tuple counted as the sum of the [Coqterms.term_size]
   of the terms of its patterns ([term_of_pat]).

   The measure is the size of each tuple, its variables counted one, and
   the occurrences of each variable, in patterns and in translated terms
   alike.  A substitution adds to a tuple, per occurrence of a variable,
   the size of its term less one, so a consequent smaller than the
   antecedent, in which no variable occurs more often than there, stays
   smaller at every instance.  A stuck term, a constructor of a type for
   which [finite_ctor] does not hold, and a translated term other than a
   variable, a constant or an application of such terms, are opaque: the
   equations of a function can rewrite a stuck term, and an equation such
   as [s = cons a s] is consistent for a coinductive type, so that fewer
   nodes give no descent along a chain of rules.  In the antecedent an
   opaque part counts one, the least a term counts, with no occurrence of
   a variable; a consequent with an opaque part does not descend.  So a
   variable of the consequent that occurs nowhere in the antecedent, as a
   witness does, makes it fail, and so does a variable that occurs there
   only inside an opaque part.  The tuples may be of different lengths, as
   those of two families of a mutual block are: one measure orders the
   tuples of every family of the block. *)
let measured_descent ~rigid ~finite_ctor antecedent consequent =
  match
    tuple_measure Antecedent ~finite_ctor ~rigid antecedent,
    tuple_measure Consequent ~finite_ctor ~rigid consequent
  with
  | Some (a, xs), Some (c, ys) ->
     let count x zs = List.length (List.filter (( = ) x) zs) in
     c < a && List.for_all (fun y -> count y ys <= count y xs) ys
  | _ -> false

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

(* [emission ~finite ~ctor_inductive ~targets c] is whether the rule of the
   candidate [c] at the targets [targets] is emitted: unless
   - the translation of the leaf's node, or of a node above it, added
     something, which is dropped ([cd_side]), so that the rule cannot be
     stated without it;
   - no constructor is eliminated and no field solved beyond the generic
     inverse ("no simplification");
   - the rule states nothing ([cd_states_nothing]);
   - an occurrence of the block ([cd_recursive]) is not known, not at the
     same parameters, of a family for which [finite] does not hold, or does
     not descend from the targets ([measured_descent], a constructor [d] finite
     where [finite (ctor_inductive d)] holds).

   The conditions read the same for a data family, whose alternatives each
   end with the equation of the subject with the constructor's spine
   ([alternative]).  A leaf with one survivor, no field solved and nothing
   eliminated is "no simplification": its rule is the generic inverse at
   the leaf's patterns.  No premise states the equation of the subject, so
   a rule of a data family that has a survivor always states something,
   and one with no survivor is the negated typing atom of the subject,
   [~$HasType(w, fin(O))].  An occurrence of the block is the typing atom
   of a field, [$HasType(u, vec(A, k))], whose entry has the field as its
   subject and descends from the targets as the atom of a [Prop]-sorted
   family does; a field whose type holds the family, as [list (tree A n)]
   does, is an occurrence that nothing is known of ([recursive_entry]). *)
let emission ~finite ~ctor_inductive ~targets c =
  not c.cd_side && (c.cd_eliminated <> 0 || c.cd_solved <> 0) &&
  not c.cd_states_nothing &&
  List.for_all
    (descending ~rigid:false ~finite ~ctor_inductive
       ~read:(fun indices -> Some indices) ~targets)
    c.cd_recursive

(* [local_fact limits ~finite ~ctor_inductive ~local_eqs offer root] is the
   record a hypothesis states, at its first layer [root], with the layers of
   its chain that [offer] gives, [local_eqs] the local equalities its
   layers were matched with.

   The record of a layer.  The full record is the consequent of
   [pattern_consequent] with the stated formulas as the premises: the
   conjuncts of the survivors that are not stated, those common to all of
   them hoisted out of their disjunction, [c1 & ... & (a1 | ... | an)];
   [$False] where nothing survives.  It is the record of the layer where
   at most [ll_survivors] constructors survive and the layer simplifies the
   generic inverse at its targets: a constructor clashed (fewer survivors
   than constructors), the family has one constructor, or a survivor
   [simplifies].  Otherwise the record is the conjuncts of
   [common_conjuncts] of the survivors that are not stated, [c1 & ... &
   cn], where there is one.  Otherwise the layer has none, as where the full
   record states nothing, every conjunct of a survivor being stated.  Never
   both records.

   The first layer.  Its full record is the fact where it is within the
   size and the clause allowances of [limits]; otherwise its common
   conjuncts are the fact, where they are within the allowances; otherwise
   there is none.  Where [ll_clauses] is [None] no record is within the
   clause allowance, there being none.  With [ll_layers] under one there is
   none.

   The chain.  Below a full record of one survivor, its recursive entries
   ([alt_recursive], at the solution) are visited, in telescope order,
   that are known, at the same parameters, of a family for which [finite]
   holds, and descend from the targets of the layer ([measured_descent], a
   constructor [d] finite where [finite (ctor_inductive d)] holds), as
   [emission] asks of a rule, with two differences.  A stuck constant
   [PStuck (Const c)], a hypothesis of the targets as [pat_of] reads it,
   counts as a variable, one node with its occurrences.  And the targets and
   the indices of the entry, as written after the solution, are compared at
   their unfolding by the replacements of [local_eqs] ([unfolded_pattern]),
   so that a layer matched through a replacement descends from what the
   replacement exposes.  With its constants counted as variables, a descent
   holds at every substitution, the unfolding included, so the unfolded
   size of the targets strictly decreases along a chain, and the
   replacements lead back to no term they replace; no substitution
   instantiates the tuples of a chain, whose constants are atoms of the
   fact, and a chain ends within [ll_layers].  An equality that only this
   measure reads justifies no conjunct and is not among the equalities of
   the fact; the trials of the layers record what the fact rests on.  The
   targets are unfolded after the work of their layer is charged, and the
   indices of an entry only where their unfolded size is below twice that
   of the targets, as it is wherever they descend.  The entries are visited
   breadth-first, in the order they are found, and [offer node re] gives
   the layer of the entry [re] of the layer of the node [node]: its targets
   are the index patterns of [re], at which the fields of the layer above
   are rigid.  The stated formulas of a layer below the first are its own
   and the conjuncts, its equations included, of the one alternative of
   each layer above it on its path: the layer stands inside their witnesses
   after their conjuncts, so each holds where it stands; they are compared
   as written, witnesses included.  A layer with no record, a layer all of
   whose conjuncts are stated among them, which says nothing, and an entry
   with no layer, attach nothing and are not descended into.  A layer with
   a record is attached below the layer above, as one more conjunct of its
   one alternative, after its own conjuncts, its equations included, and
   inside its witnesses, which the layer's targets may mention; the layers
   attached below one survivor are in the order attached.  Below a layer
   whose record is a full record of one survivor the walk goes on; a layer
   of two survivors or of common conjuncts ends it there.

   The bounds.  The fact holds at most [ll_layers] layers, the first
   included: where it holds as many and an entry is left, the walk stops,
   and so it does where [offer] refuses the work of a layer, and where the
   whole fact with a layer is over the size or the clause allowance of
   [limits]; that layer is not attached, and the fact is the one with the
   layers attached before it, which was within the allowances.  So a fact
   is never partial: a layer is in it whole, and so is its record.

   Nothing survives.  A layer of a chain whose full record has no survivor
   is below one survivor of each layer above, so the whole fact is
   [$False], with the layers from the first to it, where [$False] is
   within the allowances.

   A record is measured from its conjuncts, size and clause estimate,
   before its formula is built, so a fact over a limit is never built; the
   measures are those of the formula ([size], [clause_estimate]).  The
   equalities of the fact are those that the trials of its layers
   consulted, and of no other layer. *)
let local_fact limits ~finite ~ctor_inductive ~local_eqs offer root =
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
    if measured limits record then chain (Some (built record)) [root]
    else no_fact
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
  if limits.ll_layers < 1 then no_fact
  else
    match decide limits root with
    | No_record -> no_fact
    | Common_record cs -> common_fact cs
    | Full_record alternatives ->
       let top = at_root (Alternatives alternatives) in
       let whole = record_of top in
       (* the fact with the layers [attached], the latest first, and the
          entries [queue] to attach a layer at, breadth-first *)
       let rec walk attached queue =
         let finish () =
           chain (Some (built whole)) (List.rev attached)
         in
         match queue with
         | [] -> finish ()
         | _ :: _ when List.length attached >= limits.ll_layers -> finish ()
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
               (* the layer attached with [record], where the whole fact
                  with it is within the allowances *)
               let attach record =
                 let at = below record in
                 let before = parent.at_below in
                 parent.at_below <- before @ [at];
                 if measured limits whole then
                   walk (layer :: attached) (rest @ descent at)
                 else begin
                   parent.at_below <- before;
                   finish ()
                 end
               in
               match decide limits layer with
               | No_record -> walk attached rest
               | Full_record [] ->
                  let falsity =
                    { read_with =
                        (fun alg -> Some (alg.as_conjunct (Const "$False"))) }
                  in
                  if measured limits falsity then
                    chain (Some (built falsity))
                      (path (below (Alternatives [])))
                  else finish ()
               | Full_record alternatives -> attach (Alternatives alternatives)
               | Common_record cs -> attach (Conjuncts cs)
       in
       if measured limits whole then walk [root] (descent top)
       else
         match common_record root with
         | Some cs -> common_fact cs
         | None -> no_fact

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

(* [refresh_cover cv] is [cv] with fresh names for every variable name in
   it, bound or free: a name [var_<stem>_<n>] gets [refresh_varname
   <stem>], and any other name [x] gets [refresh_varname x], the same at
   each of its occurrences in the cover, in the targets, the demands, the
   variables with their guards and the rules alike.  The renaming is
   injective, so the cover is the same up to the names, and a variable of
   a leaf keeps its name as a binder of the leaf's rule, and in the index
   patterns and the fields of its recursive entries. *)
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
