(* The first-order pattern language of constructor indices, the record of an
   inductive family's translated inverse, and the bounded structural matcher
   that compares a constructor's index patterns with target patterns. *)

open Coqterms

(* A pattern is read from a typed term, so which constructor arguments are
   parameters, fields or proofs is fixed when it is built.  The translated
   terms in a pattern bind no variable. *)
type pat =
  | PVar of string
  (* on the pattern side, a field of the constructor, which may be solved,
     or else rigid; on the target side, rigid *)
  | PCtor of string * coqterm list * pat list
  (* a constructor; its retained parameters, translated; its informative
     fields, proofs skipped.  An application with a proof argument that the
     translation keeps is a [PStuck] *)
  | PStuck of coqterm
  (* any other term, translated; compared by identity only *)

(* The translated term of a pattern: [PCtor (d, qs, fs)] is [d] applied to
   [qs] and then to the terms of [fs]. *)
val term_of_pat : pat -> coqterm

(* [subst_pat y p q] replaces the field [y] by the pattern [p] in [q], in
   the translated terms by [term_of_pat p]. *)
val subst_pat : string -> pat -> pat -> pat

type item =
  | Field of string * coqterm
  (* an informative field and its translated guard *)
  | Payload of coqterm
  (* a proof field, as its translated proposition *)

(* An occurrence of the inductive's mutual block in a field or a payload of
   a branch ([Transl_inverse.recursive_entries] says which occurrences are
   known). *)
type recursive_entry = {
  re_family : string;
  (* the family of the occurrence *)
  re_subject : string option;
  (* the field, for a field, and [None] for a payload *)
  re_same_params : bool;
  (* whether it is known and at the parameters of the branch's own family
     instance *)
  re_indices : pat list option;
  (* the patterns of the informative index positions, with the earlier
     informative fields as variables; [None] where it is not known *)
}

(* One constructor of a family, translated once at the template's
   parameters. *)
type branch = {
  br_ctor : string;
  br_telescope : item list;
  (* the constructor's fields, in telescope order *)
  br_indices : pat list;
  (* one per informative index position, with the fields as variables *)
  br_spine : coqterm option;
  (* the translation of the constructor applied to the parameters and the
     fields, for a data family *)
  br_recursive : recursive_entry list;
  (* the occurrences of the mutual block in the fields and payloads, in
     telescope order *)
}

(* A variable of the outer part of an inverse, as the inverse states it. *)
type formal =
  | Informative of string * coqterm option
  (* an informative variable, bound, with its translated guard, or [None]
     where the inverse omits it (Hammer InversionGuardOmission) *)
  | Proof of string * coqterm
  (* a variable whose type is a proposition: that proposition, translated,
     a premise of the inverse; under Hammer ClosureGuards the inverse binds
     the variable, and the term is its translated guard *)

(* The generic inverse of a family at one instance of its parameters, in
   pieces.  A branch can mention the index formals, so a formula assembled
   at other targets takes it through [branch_at_targets] first. *)
type template = {
  tm_params : formal list;
  (* the formal parameters, in telescope order; empty at actual
     parameters *)
  tm_formals : formal list;
  (* the index formals, in telescope order: their informative entries are
     in the order of the positions of [br_indices] *)
  tm_subject : string option;
  (* the variable of the inhabitant, bound, for a data family, and under
     Hammer ClosureGuards for a [Prop]-sorted one *)
  tm_atom : coqterm;
  (* what the inverse states of the subject: its guard at the family when
     it is bound, else the family's proposition over the formals *)
  tm_branches : branch list;
}

(* [tm] with fresh names for every binder it binds, so that no two formulas
   share a binder name. *)
val refresh_template : template -> template

(* The name of a variable of the outer part. *)
val formal_name : formal -> string

(* The names of the informative variables among [formals]. *)
val informative_names : formal list -> string list

(* [branch_at_targets tm ~targets br] is the branch [br] of [tm] with the
   targets, one per informative index formal, in the place of those
   formals. *)
val branch_at_targets : template -> targets:pat list -> branch -> branch

(* Local equalities prepared for the matcher ([match_indices]). *)
type local_equalities

(* [prepare_local_equalities eqs] prepares the unconditional equalities
   [(name, lhs, rhs)] in the order of the caller, once for every match. *)
val prepare_local_equalities : (string * pat * pat) list -> local_equalities

(* No local equality. *)
val no_local_equalities : local_equalities

(* [match_indices ~local_eqs ~targets br] compares the targets with
   [br.br_indices], position by position, with no reduction and no search.
   It gives the solved fields with their solutions, in solving order, and
   the residual equations [(target, pattern)], or [None] where two distinct
   constructors of one data inductive meet, so that the branch is
   impossible at the targets; and the names of the local equalities that
   the trial consulted, past a clash, in the order of first use and each
   once. *)
val match_indices :
  local_eqs:local_equalities -> targets:pat list -> branch ->
  ((string * pat) list * (pat * pat) list) option * string list

(* An alternative of a rule: the disjunct a constructor contributes, in
   pieces.  [alt_links] are the witnesses and conjuncts of its fields and
   payloads, in telescope order; a witness binds the links after it and the
   equations, which come after the links. *)
type link =
  | Witness of string
  | Conjunct of coqterm

type alternative = {
  alt_links : link list;
  alt_equations : coqterm list;
  alt_recursive : recursive_entry list;
}

(* [alternative ~subject br solved residual] is the alternative of the branch
   [br] at the match [(solved, residual)], with [subject] the variable
   of the inhabitant of a data family, stated equal to the spine. *)
val alternative :
  subject:string option -> branch -> (string * pat) list ->
  (pat * pat) list -> alternative

(* What the generic inverse states over [alternatives]: [atom] implies their
   disjunction, or the negated [atom] with no alternative. *)
val inverse_body : atom:coqterm -> alternative list -> coqterm

(* [clause_estimate fm] estimates the clauses of the clausal normal form of
   the first-order formula [fm] of the translation, in time linear in [fm];
   it saturates at a cap. *)
val clause_estimate : coqterm -> int

(* Whether the match [(solved, residual)] of [br] at [targets] solves
   a field, or leaves fewer nontrivial residual equations than the generic
   branch at the same indices has. *)
val simplifies :
  targets:pat list -> branch -> (string * pat) list -> (pat * pat) list ->
  bool

(* A layer of a local fact: its node, the translation's own; its targets;
   the number of constructors of its family; the formulas that the problem
   states otherwise; the survivors' alternatives, in constructor order, each
   with whether its match [simplifies]; and the local equalities that each
   trial consulted. *)
type 'n layer = {
  ly_node : 'n;
  ly_targets : pat list;
  ly_constructors : int;
  ly_stated : coqterm list;
  ly_survivors : (alternative * bool) list;
  ly_used : string list list;
}

(* Whether a layer states something that the problem does not: that at most
   [opt_spec_hyp_survivors] constructors survive and the layer simplifies the
   generic inverse, or a conjunct common to the survivors. *)
val states_more : 'n layer -> bool

(* What the translation offers at a recursive entry: its layer; no layer,
   where the family of the entry has no template, the entry's indices are
   not read, or they do not match the template's informative formals in
   number; or nothing, where the work of the layer is refused, which stops
   the chain. *)
type 'n offer =
  | Layer of 'n layer
  | No_layer
  | Refused

(* The local fact of a hypothesis, [None] where it has none, the nodes of its
   layers, and the names of the local equalities that the trials of its layers
   consulted, sorted and each once. *)
type 'n local_chain = {
  lc_fact : coqterm option;
  lc_nodes : 'n list;
  lc_equalities : string list;
}

(* [local_fact ~inverse_clauses ~local_eqs offer root] is the fact a
   hypothesis states at its first layer [root], with the layers of its chain
   that [offer] gives below a single survivor, at its recursive entries that
   descend; [local_eqs] are the local equalities its layers were matched
   with.  A fact is within the bounds [opt_spec_hyp_*] of [Coq_transl_opts],
   its clause allowance relative to [inverse_clauses], the clause estimate of
   the generic inverse; it is never partial. *)
val local_fact :
  inverse_clauses:int -> local_eqs:local_equalities ->
  ('n -> recursive_entry -> 'n offer) -> 'n layer -> 'n local_chain

(* The work, in visited term nodes, of matching every branch of [tm] at
   [targets] and assembling its alternative; saturating. *)
val visit_work :
  template -> local_eqs:local_equalities -> targets:pat list -> int
