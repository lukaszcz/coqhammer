(* Typing and type destruction *)

open Coqterms

type coqvalue

val eval : coqterm -> coqvalue
val reify : coqvalue -> coqterm

(* The declaration of a name.  [None] when the name has none, or when it cannot be
   converted, e.g. for a primitive string in it. *)
val find_def : string -> coqdef option

val is_constructor : string -> bool

(* Whether a type is a proposition; fails where it cannot tell. *)
val check_prop : coqcontext -> coqterm -> bool

(* Whether [check_prop] holds of a type, and whether it does not; both are false
   where it fails.  It does not hold of a type headed by a constant without a
   declaration, so [is_informative] does. *)
val is_prop : coqcontext -> coqterm -> bool
val is_informative : coqcontext -> coqterm -> bool

val check_proof_var : coqcontext -> string (* variable name *) -> bool
val check_type_target_is_prop : coqterm (* type *) -> bool
val check_type_target_is_type : coqterm (* type *) -> bool
(* whether the target of a type, after its products, is [Prop], [Set] or [Type] *)
val check_type_target_is_sort : coqterm (* type *) -> bool

(* In e.g. Pi x : alpha. Pi y : beta . c x y: args = [(x, alpha); (y, beta)]; target = c x y;
   app target = c; targs = [x; y] *)
val destruct_type : coqterm (* type *) -> coqterm (* target *) * (string * coqterm) list (* args *)
val destruct_type_app : coqterm (* type *) ->
  coqterm (* app target *) * coqterm list (* targs *) * (string * coqterm) list (* args *)

val get_type_args : coqterm (* type *) -> (string * coqterm) list
val get_type_app_target : coqterm (* type *) -> coqterm

(* For each parameter of a constant or a variable of the context, whether its
   type is known to be a proposition; no parameters when the type of the head is
   not known. *)
val proof_parameters : coqcontext -> coqterm -> bool list

(* [is_constructor] and [proof_parameters] are cached for as long as the
   definitions hash is the same. *)
val clear_declaration_caches : unit -> unit
