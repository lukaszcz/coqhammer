(* What the translation of a case expression reads of its scrutinee and its
   branches; no function here translates a term. *)

open Coqterms

(* [rigid_clash ctx u t]: whether the terms [u] and [t] of [ctx] differ at
   corresponding constructor heads, so that no instance of them is equal.
   [false] wherever that cannot be decided. *)
val rigid_clash : coqcontext -> coqterm -> coqterm -> bool

(* The type of the scrutinee as the return predicate binds it, given the
   arity of the inductive, the predicate and the number of parameters. *)
val get_case_scrutinee_type : coqterm -> coqterm -> int -> coqterm

(* The parameters of that type. *)
val get_case_params : coqterm -> coqterm -> int -> coqterm list

(* [subst_proof_args ctx args body]: [body] with the proofs among the
   telescope [args], bound after [ctx], replaced by proof casts. *)
val subst_proof_args : coqcontext -> (string * coqterm) list -> coqterm ->
  coqterm

(* [refresh_case_args vars args]: the telescope [args] with the names that
   [vars] or an earlier argument has renamed. *)
val refresh_case_args : (string * coqterm) list -> (string * coqterm) list ->
  (string * coqterm) list

(* [prepare_case_branch vars indname params params_num constrs branches
   indices informative cname]: of the branch of [cname], the arguments it
   binds, the patterns of its result indices, the constructor applied to its
   arguments, and its body. *)
val prepare_case_branch : (string * coqterm) list -> string -> coqterm list ->
  int -> string list -> (int * coqterm) list -> coqterm list -> bool list ->
  string -> (string * coqterm) list * coqterm list * coqterm * coqterm

(* The body of the one branch of a case on a subset value, which stands for
   its own carrier, the argument at the given position. *)
val collapse_subset_case : matched_term:coqterm ->
  vars:(string * coqterm) list -> constrs:string list ->
  branches:(int * coqterm) list -> (string * coqterm) list -> int -> coqterm
val is_acc_ind : string -> bool

(* The index telescope of the inductive of the given arity at the given
   parameters, whose number is the last argument. *)
val case_index_formals : coqterm -> coqterm list -> int ->
  (string * coqterm) list

(* [constructor_index_condition formals informative indices patterns]: the
   equalities of [indices] with [patterns] at the informative positions,
   [None] where there are none. *)
val constructor_index_condition : (string * coqterm) list -> bool list ->
  coqterm list -> coqterm list -> coqterm option

(* The type of a term as far as its form tells it. *)
val infer_term_type : coqcontext -> coqterm -> coqterm option

(* Normalizes the redexes that [Program] leaves in the body of a well-founded
   recursion: applied abstractions, lets, and projections of packed
   arguments. *)
val program_wf_simpl : coqterm -> coqterm

(* Drops what was read from the declarations. *)
val clear_declarations : unit -> unit
