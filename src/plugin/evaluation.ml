(* Lazy evaluation of closed Rocq terms in a bounded number of steps.  The
   reductions of the kernel have no such bound and call no hook, and a limit on
   their time would make the problems differ from run to run. *)

open Hammer_lib
open Coqterms

type value =
  | Literal of Constr.t
  | Data of Names.constructor * value Lazy.t list
  | Elements of value Lazy.t Parray.t
  | Function of (value Lazy.t -> value)
  | Term of coqterm

exception No_value

(* The steps left in the problem and in the current evaluation. *)
let problem_steps = ref 0
let steps = ref 0

(* The values of the constants. *)
let constants = ref Names.Cmap_env.empty

(* A value whose evaluation ran out of steps remembers that it has failed, and
   may have a value in an evaluation with more steps left. *)
let tick n =
  if n > !steps then begin
    constants := Names.Cmap_env.empty;
    raise No_value
  end;
  steps := !steps - n

(* The time of the steps of one problem is a small part of that of preparing it,
   and no single evaluation takes them all.  The exception is an array of which
   old versions are used: an operation on one takes time proportional to the
   number of changes between it and the version used last, which is not counted.
   A problem that alternates between versions may take seconds. *)
let max_problem_steps = 1000000
let max_steps = max_problem_steps / 10

let bounded f =
  let given = min max_steps !problem_steps in
  steps := given;
  let finish () = problem_steps := !problem_steps - (given - !steps) in
  Fun.protect ~finally:finish f

let constant_name c = Hhutils.get_global_name (Names.GlobRef.ConstRef c)

let rec to_term = function
  | Literal v ->
     begin match Constr.kind v with
     | Constr.String s -> tick (String.length (Pstring.to_string s))
     | _ -> tick 1
     end;
     Const (Option.get (Coq_convert.literal_name v))
  | Data (c, args) ->
     tick 1;
     mk_long_app (Const (Hhutils.get_global_name (Names.GlobRef.ConstructRef c)))
       (List.map (fun arg -> to_term (Lazy.force arg)) args)
  | Term tm -> tick (term_size tm); tm
  | Elements _ | Function _ -> raise No_value

let apply f arg =
  match f with
  | Function f -> f arg
  | Data (c, args) -> Data (c, args @ [arg])
  | Term tm -> Term (App (tm, to_term (Lazy.force arg)))
  | Literal _ | Elements _ -> raise No_value

let literal v =
  match Lazy.force v with Literal v -> v | _ -> raise No_value

let int v = match Constr.kind (literal v) with Constr.Int i -> i | _ -> raise No_value

let elements v = match Lazy.force v with Elements a -> a | _ -> raise No_value

(* The steps for making an array or a string, of which the time of one step
   fills about 8 elements. *)
let tick_length length = tick (Uint63.to_int_min length max_int / 8)

let env = ref Environ.empty_env
let sigma = ref Evd.empty

(* The translation leaves out transports along equalities, so a scrutinee may
   have another type than that of its [match]. *)
let rec eval vars t =
  tick 1;
  match Constr.kind t with
  | Constr.Rel n -> Lazy.force (List.nth vars (n - 1))
  | Constr.Cast (t, _, _) -> eval vars t
  | Constr.Lambda (_, _, t) -> Function (fun arg -> eval (arg :: vars) t)
  | Constr.LetIn (_, v, _, t) -> eval (lazy (eval vars v) :: vars) t
  | Constr.App (f, args) ->
     Array.fold_left (fun f arg -> apply f (lazy (eval vars arg))) (eval vars f) args
  | Constr.Construct (c, _) -> Data (c, [])
  | Constr.Const (c, _) -> constant c
  | Constr.Ind (ind, _) -> Term (Const (Hhutils.get_ind_name ind))
  | Constr.Case (ci, _, _, _, _, t, branches) ->
     begin match eval vars t with
     | Data ((ind, i), args)
          when Names.Ind.CanOrd.equal ind ci.ci_ind
               && ci.ci_cstr_ndecls = ci.ci_cstr_nargs ->
        eval (List.rev_append (Hhlib.drop ci.ci_npar args) vars) (snd branches.(i - 1))
     | _ -> raise No_value
     end
  | Constr.Fix ((_, i), (_, _, bodies)) ->
     let rec vars' =
       lazy (List.rev_append
               (List.map (fun t -> lazy (eval (Lazy.force vars') t))
                  (Array.to_list bodies))
               vars)
     in
     eval (Lazy.force vars') bodies.(i)
  | Constr.Proj (p, _, t) ->
     begin match eval vars t with
     | Data ((ind, _), args)
          when Names.Ind.CanOrd.equal ind (Names.Projection.inductive p) ->
        Lazy.force (List.nth args Names.Projection.(npars p + arg p))
     | _ -> raise No_value
     end
  | Constr.Int _ | Constr.Float _ | Constr.String _ -> Literal t
  | Constr.Array (_, a, default, _) ->
     let element t = lazy (eval vars t) in
     tick (Array.length a);
     Elements (Parray.of_array (Array.map element a) (element default))
  | _ -> raise No_value

(* A type stays as it is, so that it is written as elsewhere. *)
and constant c =
  match Names.Cmap_env.find_opt c !constants with
  | Some v -> Lazy.force v
  | None ->
     let cb = Environ.lookup_constant c !env in
     let v =
       lazy
         (match cb.const_body with
          | _ when Term.isArity cb.const_type -> Term (Const (constant_name c))
          | Declarations.Def t -> eval [] t
          | Declarations.Primitive op -> primitive op (CPrimitives.arity op) []
          | _ -> raise No_value)
     in
     constants := Names.Cmap_env.add c v !constants;
     Lazy.force v

(* The primitive operation [op] on [args], last first, and [n] more. *)
and primitive op n args =
  if n > 0 then
    Function (fun arg -> primitive op (n - 1) (arg :: args))
  else
    match op, args with
    | CPrimitives.Arraymake, [x; n; _] ->
       tick_length (int n);
       Elements (Parray.make (int n) x)
    | CPrimitives.Arrayget, [i; a; _] -> Lazy.force (Parray.get (elements a) (int i))
    | CPrimitives.Arraydefault, [a; _] -> Lazy.force (Parray.default (elements a))
    | CPrimitives.Arrayset, [x; i; a; _] ->
       Elements (Parray.set (elements a) (int i) x)
    | CPrimitives.Arraycopy, [a; _] ->
       tick_length (Parray.length (elements a));
       Elements (Parray.copy (elements a))
    | CPrimitives.Arraylength, [a; _] ->
       Literal (Constr.mkInt (Parray.length (elements a)))
    | _ ->
       let argument arg =
         let v = literal arg in
         begin match Constr.kind v with
         | Constr.String s -> tick_length (Pstring.length s)
         | _ -> ()
         end;
         EConstr.of_constr v
       in
       begin match op, args with
       | CPrimitives.Stringmake, [_; n] -> tick_length (int n)
       | _ -> ()
       end;
       let args = List.rev_map argument args in
       match
         Reductionops.CredNative.red_prim !env !sigma op EConstr.EInstance.empty
           (Array.of_list args)
       with
       | Some t -> eval [] (EConstr.Unsafe.to_constr t)
       | None -> raise No_value

let reset () =
  env := Global.env ();
  sigma := Evd.from_env !env;
  constants := Names.Cmap_env.empty;
  problem_steps := max_problem_steps
