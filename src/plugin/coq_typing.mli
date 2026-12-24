(* Typing and type destruction *)

open Coqterms

type coqvalue

val eval : coqterm -> coqvalue
val reify : coqvalue -> coqterm

(* The declaration of a name.  [None] when the name has none, or when it cannot be
   converted, e.g. for a primitive string in it. *)
val find_def : string -> coqdef option

(* Constructorhood is answered from the definitions hash and cached, so the
   cache belongs to the same lifetime as the hash. *)
val is_constructor : string -> bool
val clear_constructor_hash : unit -> unit

(* Whether a type is a proposition; fails where it cannot tell. *)
val check_prop : coqcontext -> coqterm -> bool

(* Whether a type is known to be a proposition, and whether it is known not to be
   one. *)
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
