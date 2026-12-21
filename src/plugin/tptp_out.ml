(* Writing already translated problems in TPTP FOF or SMT-LIB format *)

open Hammer_lib
open Coqterms
open Coq_transl_opts
open Hhlib

type format = Tptp | Smtlib

let extension = function Tptp -> ".p" | Smtlib -> ".smt2"

let format_of_file fname =
  if Filename.check_suffix fname (extension Smtlib) then Smtlib else Tptp

let out_format = ref Tptp

let const_hash = Hashtbl.create 100
let pred_hash = Hashtbl.create 100
let mconst_hash = Hashtbl.create 100
let tconst_hash = Hashtbl.create 100
(* the SMT-LIB signature (is a predicate, arity) of each symbol written, which
   the preamble declares; the translation writes each name with one signature *)
let smt_hash = Hashtbl.create 100

(* The bindings of [tbl], in the byte order of their keys, so that the text
   of a problem depends on the problem alone: [Hashtbl.iter] follows the
   bucket array, which [Hashtbl.clear] keeps at its largest size so far. *)
let sorted_bindings tbl =
  List.sort (fun (k1, _) (k2, _) -> String.compare k1 k2)
    (Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl [])

(* These reserved symbols are fresh FOL predicates, independent of [happ]. *)
let is_constructor_bit_predicate c = String.starts_with ~prefix:"$_ctor_bit_" c

(* The predicates that are no application of a constant: [$HasType] and the
   constructor bits. *)
let is_reserved_predicate c = c = "$HasType" || is_constructor_bit_predicate c

(******************************************************************************)
(* Constant hashes *)

let rec add_consts_to_hash tm =
  match tm with
  | Var(_) ->
      ()
  | Const(c) ->
      Hashtbl.replace const_hash c 0
  | App(_) ->
      begin
        let (x, args) = flatten_app tm
        in
        begin
          match x with
          | Const(c) when not (is_constructor_bit_predicate c) ->
            let n = List.length args
            and m = try Hashtbl.find const_hash c with Not_found -> Stdlib.max_int
            in
            if n < m then
              Hashtbl.replace const_hash c n
          | _ ->
            ()
        end;
        List.iter add_consts_to_hash args
      end
  | Quant(_, (_, _, body)) ->
      add_consts_to_hash body
  | Equal(x, y) ->
      add_consts_to_hash x;
      add_consts_to_hash y
  | _ -> failwith "not FOL"

let rec prune_pred_hash tm =
  assert (is_fol tm);
  match tm with
  | Const(c) ->
    Hashtbl.replace pred_hash c (-1)
  | Equal(x, y) ->
    prune_pred_hash x;
    prune_pred_hash y
  | App(_) when opt_multiple_arity_optimization ->
    let (x, args) = flatten_app tm
    in
    begin
      match x with
      | Const(c) ->
        let n = List.length args
        in
        assert (n > 0);
        Hashtbl.replace pred_hash (c ^ "_$a" ^ string_of_int n) (-1)
      | _ ->
        ()
    end;
    List.iter prune_pred_hash args
  | App(x, y) ->
    prune_pred_hash x;
    prune_pred_hash y
  | Var(_) ->
    ()
  | _ ->
    print_coqterm tm;
    failwith "prune_pred_hash"

let rec build_pred_hash tm =
  assert (is_fol tm);
  match tm with
  | Quant(_, (_, ty, body)) ->
    assert (ty = type_any);
    build_pred_hash body
  | App(App(Const(c), x), y) when is_bin_logop c ->
    build_pred_hash x;
    build_pred_hash y
  | App(Const("~"), x) ->
    build_pred_hash x
  | App(_) ->
    let (x, args) = flatten_app tm
    in
    begin
      match x with
      | Const(c) when not (is_reserved_predicate c) ->
        let n = List.length args
        in
        assert (n > 0);
        if opt_multiple_arity_optimization then
          begin
            let c2 = c ^ "_$a" ^ string_of_int n
            in
            if not (Hashtbl.mem pred_hash c2) then
              Hashtbl.replace pred_hash c2 n
          end
        else
          let m = try Hashtbl.find pred_hash c with Not_found -> Hashtbl.add pred_hash c n; n
          in
          if n <> m then
            Hashtbl.replace pred_hash c (-1)
      | _ ->
        ()
    end;
    List.iter prune_pred_hash args
  | Const(c) ->
    begin
      try
        let n = Hashtbl.find pred_hash c
        in
        if n <> 0 && not opt_multiple_arity_optimization then
          Hashtbl.replace pred_hash c (-1)
      with Not_found ->
        Hashtbl.add pred_hash c 0
    end
  | _ ->
    prune_pred_hash tm

let rec build_mconst_hash tm =
  match tm with
  | Var(_) | Const(_) ->
      ()
  | App(_) ->
      begin
        let (x, args) = flatten_app tm
        in
        begin
          match x with
          | Const(c) when not (is_logop c || is_reserved_predicate c) ->
            let n = List.length args
            in
            Hashtbl.replace mconst_hash (c ^ "_$a" ^ string_of_int n) (n, c)
          | _ ->
            ()
        end;
        List.iter build_mconst_hash args
      end
  | Quant(_, (_, _, body)) ->
      build_mconst_hash body
  | Equal(x, y) ->
      build_mconst_hash x;
      build_mconst_hash y
  | _ -> failwith "not FOL"

let rec build_tconst_hash tm =
  match tm with
  | Var(_) | Const(_) ->
      ()
  | App(App(Const("$HasType"), _), ty) ->
      begin
        let (x, args) = flatten_app ty
        in
        begin
          match x with
          | Const(c) ->
            Hashtbl.replace tconst_hash c (List.length args)
          | _ ->
            ()
        end
      end
  | App(App(Const(c), x), y) when is_bin_logop c ->
    build_tconst_hash x;
    build_tconst_hash y
  | App(Const("~"), x) ->
    build_tconst_hash x
  | Quant(_, (_, _, body)) ->
    build_tconst_hash body
  | App(_, _) | Equal(_, _) ->
    ()
  | _ -> failwith "not FOL"

(******************************************************************************)
(* Escaping *)

(* Escape characters not accepted by the TPTP format. *)
let escape_to_hex s =
  let n = ref 0 in
  for i = 0 to String.length s - 1 do
    n := !n + (match String.unsafe_get s i with
     'a'|'b'|'c'|'d'|'e'|'f'|'g'|'h'|'i'|'j'|'k'|'l'|'m'|'n'|'o'|'p'|'q'|'r'|'s'|'t'|'u'|'v'|'w'|'x'|'y'|'z'
    |'A'|'B'|'C'|'D'|'E'|'F'|'G'|'H'|'I'|'J'|'K'|'L'|'M'|'N'|'O'|'P'|'Q'|'R'|'S'|'T'|'U'|'V'|'W'|'X'|'Y'|'Z'
    |'0'|'1'|'2'|'3'|'4'|'5'|'6'|'7'|'8'|'9' -> 1
    |'_' -> 2 | _ -> 3)
  done;
  if !n = String.length s then s else begin
    let s' = Bytes.create !n in
    n := 0;
    for i = 0 to String.length s - 1 do begin
      match String.unsafe_get s i with
      ('a'|'b'|'c'|'d'|'e'|'f'|'g'|'h'|'i'|'j'|'k'|'l'|'m'|'n'|'o'|'p'|'q'|'r'|'s'|'t'|'u'|'v'|'w'|'x'|'y'|'z'
      |'A'|'B'|'C'|'D'|'E'|'F'|'G'|'H'|'I'|'J'|'K'|'L'|'M'|'N'|'O'|'P'|'Q'|'R'|'S'|'T'|'U'|'V'|'W'|'X'|'Y'|'Z'
      |'0'|'1'|'2'|'3'|'4'|'5'|'6'|'7'|'8'|'9' as c) -> Bytes.unsafe_set s' !n c
      | '_' -> Bytes.unsafe_set s' !n '_'; incr n; Bytes.unsafe_set s' !n '_'
      | c -> let c = Char.code c in
             Bytes.unsafe_set s' !n '_'; incr n;
             Bytes.unsafe_set s' !n (Printf.sprintf "%x" (c / 16)).[0]; incr n;
             Bytes.unsafe_set s' !n (Printf.sprintf "%x" (c mod 16)).[0]
    end; incr n; done;
    Bytes.to_string s'
  end

let is_primed name =
  name.[0] = '\'' && name.[String.length name - 1] = '\''
let add_prime s =
  if is_primed s then s else "\'" ^ s ^ "\'"

(* A premise name is emitted as a single-quoted TPTP atom.  Two kinds of byte
   cannot survive verbatim: a prime, which TPTP would escape as \' but z3_tptp
   rejects (it does not implement the backslash escapes and drops the whole
   problem), and any non-ASCII byte, which appears in Unicode Coq identifiers
   (e.g. a subscript such as l1) and which z3_tptp also refuses inside a quoted
   atom.  EProver and Vampire tolerate both, but z3_tptp is the least
   compliant, so encode everything it cannot read.  The tilde is the escape
   marker: a prime becomes ~q and a literal tilde ~t (a Coq identifier never
   contains a tilde), and every other byte outside the safe printable-ASCII
   range is written ~ followed by two lowercase hex digits.  The safe range is
   0x20..0x7e minus the prime, the backslash and the tilde, all of which need
   escaping in their own right.  provers.ml reverses this with decode_thm_name
   when reading a name back out of a proof. *)
let escape_special_thm s =
  let buf = Buffer.create (String.length s) in
  String.iter
    (fun c ->
      match c with
      | '\'' -> Buffer.add_string buf "~q"
      | '~' -> Buffer.add_string buf "~t"
      | _ ->
          let b = Char.code c in
          if b >= 0x20 && b <= 0x7e && c <> '\\' then Buffer.add_char buf c
          else Buffer.add_string buf (Printf.sprintf "~%02x" b))
    s;
  Buffer.contents buf

let escape_var s = "V" ^ escape_to_hex s
let escape_const s = "c" ^ escape_to_hex s
(* In SMT-LIB the quoted TPTP atom is itself quoted: its primes keep premise
   names apart from the function symbols, which share their namespace. *)
let escape_thm s =
  let s = if (s.[0] = '\'') then s else add_prime (escape_special_thm s) in
  match !out_format with
  | Tptp -> s
  | Smtlib -> "|" ^ s ^ "|"

(******************************************************************************)
(* Concrete syntax *)

(* f(a1,...,an), or f when n = 0; each argument is written by a thunk *)
let write_app out ?(sep=",") pred f args =
  let n = List.length args in
  match !out_format with
  | Tptp ->
     out f;
     if n > 0 then
       begin
         out "(";
         oiter out (fun a -> a ()) sep args;
         out ")"
       end
  | Smtlib ->
     Hashtbl.replace smt_hash f (pred, n);
     if n = 0 then
       out f
     else
       begin
         out ("(" ^ f ^ " ");
         oiter out (fun a -> a ()) " " args;
         out ")"
       end

(* a binary connective or the equality *)
let write_binop out op x y =
  match !out_format with
  | Tptp ->
     out "("; x (); out (" " ^ op ^ " "); y (); out ")"
  | Smtlib ->
     let op =
       match op with
       | "&" -> "and" | "|" -> "or" | "<=>" -> "=" | _ -> op
     in
     out ("(" ^ op ^ " "); x (); out " "; y (); out ")"

let write_neg out x =
  match !out_format with
  | Tptp -> out "~ ("; x (); out ")"
  | Smtlib -> out "(not "; x (); out ")"

let write_quant out op vars body =
  match !out_format with
  | Tptp ->
     out (op ^ "[");
     oiter out out "," vars;
     out "]:";
     body ()
  | Smtlib ->
     out (if op = "!" then "(forall (" else "(exists (");
     oiter out (fun v -> out ("(" ^ v ^ " U)")) " " vars;
     out ") ";
     body ();
     out ")"

type role = Axiom | Conjecture

(* a named formula; SMT-LIB asserts the negation of the conjecture *)
let write_named out role name body =
  match !out_format with
  | Tptp ->
     let role = match role with Axiom -> "axiom" | Conjecture -> "conjecture" in
     out ("fof(" ^ escape_thm name ^ ", " ^ role ^ ", ");
     body ();
     out ").\n"
  | Smtlib ->
     out "(assert (! ";
     if role = Conjecture then write_neg out body else body ();
     out (" :named " ^ escape_thm name ^ "))\n")

(******************************************************************************)
(* Writing *)

let rec write_fol_rapp out write f args =
  match args with
  | [] ->
      f ()
  | h :: t ->
      write_app out false "happ" [(fun () -> write_fol_rapp out write f t); (fun () -> write h)]

let write_fol_app out write f args = write_fol_rapp out write f (List.rev args)

let rec write_fol_term out tm =
  match tm with
  | Const(c) ->
      write_app out false (escape_const c) []
  | Var(v) ->
      out (escape_var v)
  | Equal(x, y) ->
      write_app out ~sep:", " false (escape_const "=")
        [(fun () -> write_fol_term out x); (fun () -> write_fol_term out y)]
  | App(_) ->
      let (x, args) = flatten_app tm
      in
      begin
        match x with
        | Const(c) ->
          if opt_multiple_arity_optimization ||
            (opt_hastype && Hashtbl.mem tconst_hash c &&
               Hashtbl.find tconst_hash c = List.length args)
          then
            write_fol_appterm out false (c ^ "_$a" ^ string_of_int (List.length args)) args
          else
            let n =
              if opt_arity_optimization then
                Hashtbl.find const_hash c
              else
                0
            in
            assert (n <= List.length args);
            write_fol_papp out c n args
        | Var(_) ->
            write_fol_app out (write_fol_term out) (fun () -> write_fol_term out x) args
        | _ ->
            print_newline ();
            print_coqterm x;
            print_coqterm tm;
            failwith "write_fol_term (2)"
      end
  | _ ->
      print_newline ();
      print_coqterm tm;
      failwith "write_fol_term"

and write_fol_appterm out pred c args =
  write_app out pred (escape_const c) (List.map (fun a () -> write_fol_term out a) args)

and write_fol_papp out c n args =
  write_fol_app out (write_fol_term out)
    begin fun () ->
      write_fol_appterm out false c (Hhlib.take n args)
    end
    (Hhlib.drop n args)

let write_p out tm = write_app out true "p" [fun () -> write_fol_term out tm]

let write_t out y ty =
  write_app out ~sep:", " true "t" [(fun () -> write_fol_term out y); ty]

let rec write_fol_formula out tm =
  assert (is_fol tm);
  match tm with
  | Quant(op, (vname, ty, body)) ->
      assert (ty = type_any);
      let (body2, vars) = flatten_fol_quant op tm
      in
      write_quant out op (List.map escape_var vars) (fun () -> write_fol_formula out body2)
  | Equal(x, y) ->
      write_binop out "=" (fun () -> write_fol_term out x) (fun () -> write_fol_term out y)
  | App(App(Const(c), x), y) when is_bin_logop c ->
      write_binop out c (fun () -> write_fol_formula out x) (fun () -> write_fol_formula out y)
  | App(Const("~"), x) ->
      write_neg out (fun () -> write_fol_formula out x)
  | App(App(Const("$HasType"), y), ty) ->
    let (x, args) = flatten_app ty
    in
    begin
      match x with
      | Const(c) when Hashtbl.find tconst_hash c = List.length args ->
        write_fol_appterm out true (c ^ "_$t") (args @ [y])
      | _ ->
        write_t out y (fun () -> write_fol_term out ty)
    end
  | App(Const(c), x) when is_constructor_bit_predicate c ->
      write_fol_appterm out true c [x]
  | App(_) when opt_predicate_optimization ->
      let (x, args) = flatten_app tm
      in
      begin
        match x with
        | Const(c) ->
          if opt_multiple_arity_optimization then
            begin
              let n = List.length args
              in
              let c2 = (c ^ "_$a" ^ string_of_int n)
              in
              if Hashtbl.find pred_hash c2 <> (-1) then
                write_fol_appterm out true c2 args
              else
                write_p out tm
            end
          else
            begin
              let n = Hashtbl.find pred_hash c
              in
              if n >= 0 then
                begin
                  assert (n = List.length args);
                  write_fol_appterm out true c args
                end
              else
                write_p out tm
            end
        | _ ->
          write_p out tm
      end
  | _ ->
      write_p out tm

let write_fol role out (name, formula) =
  write_named out role name (fun () -> write_fol_formula out formula)

let write_mult_arity_axioms out =
  let do_write k v n m =
    let rec hlp lst n =
      if n = 0 then
        begin
          let args = List.map (fun name -> Var(name)) lst
          in
          write_quant out "!" (List.map escape_var lst)
            begin fun () ->
              if opt_predicate_optimization && Hashtbl.find pred_hash k <> (-1) then
                write_binop out "<=>"
                  (fun () -> write_app out true "p" [fun () -> write_fol_papp out v m args])
                  (fun () -> write_fol_appterm out true k args)
              else
                write_binop out "="
                  (fun () -> write_fol_papp out v m args)
                  (fun () -> write_fol_appterm out false k args)
            end
        end
      else
        let vname = "$X" ^ string_of_int n
        in
        hlp (vname :: lst) (n - 1)
    in
    write_named out Axiom ("$adef_" ^ k) (fun () -> hlp [] n)
  in
  List.iter
    begin fun (k, (n, v)) ->
      if opt_always_zero_arity && not (Hashtbl.mem tconst_hash v) then
        do_write k v n 0
      else
        let m = Hashtbl.find const_hash v
        in
        if n <> m then
          do_write k v n m
    end
    (sorted_bindings mconst_hash)

let write_type_axioms out =
  let rec hlp c lst n =
    if n = 0 then
      begin
        let args = List.map (fun name -> Var(name)) lst
        in
        let k = List.length args
        in
        let c2 =
          if k = 0 then c
          else if opt_multiple_arity_optimization then c ^ "_$a" ^ string_of_int k
          else c
        in
        write_quant out "!" (List.map escape_var (lst @ ["$Y"]))
          begin fun () ->
            write_binop out "<=>"
              (fun () -> write_fol_appterm out true (c ^ "_$t") (args @ [Var("$Y")]))
              (fun () -> write_t out (Var("$Y")) (fun () -> write_fol_appterm out false c2 args))
          end
      end
    else
      let vname = "$X" ^ string_of_int n
      in
      hlp c (vname :: lst) (n - 1)
  in
  List.iter
    begin fun (c, n) ->
      write_named out Axiom ("$tdef_" ^ c) (fun () -> hlp c [] n)
    end
    (sorted_bindings tconst_hash)

let clear_hashes () =
  Hashtbl.clear tconst_hash;
  Hashtbl.clear mconst_hash;
  Hashtbl.clear const_hash;
  Hashtbl.clear pred_hash;
  Hashtbl.clear smt_hash

let write_fol_problem fmt out axioms thm =
  log 1 ("write_fol_problem: " ^ fst thm);
  out_format := fmt;
  clear_hashes ();
  if opt_hastype then
    begin
      List.iter build_tconst_hash (List.map snd axioms);
      build_tconst_hash (snd thm)
    end;
  if opt_multiple_arity_optimization then
    begin
      List.iter build_mconst_hash (List.map snd axioms);
      build_mconst_hash (snd thm)
    end;
  if opt_arity_optimization || opt_multiple_arity_optimization then
    begin
      List.iter add_consts_to_hash (List.map snd axioms);
      add_consts_to_hash (snd thm)
    end;
  if opt_predicate_optimization then
    begin
      List.iter build_pred_hash (List.map snd axioms);
      build_pred_hash (snd thm)
    end;
  let write_body out =
    List.iter (write_fol Axiom out) axioms;
    if opt_multiple_arity_optimization then
      begin
        write_mult_arity_axioms out
      end;
    if opt_hastype then
      begin
        write_type_axioms out
      end;
    write_fol Conjecture out thm
  in
  begin
    match fmt with
    | Tptp ->
       write_body out
    | Smtlib ->
       (* SMT-LIB declares the symbols before the assertions that use them, so
          the assertions are buffered until writing them has collected the
          symbols *)
       let buf = Buffer.create 65536 in
       write_body (Buffer.add_string buf);
       out "(set-logic UF)\n(declare-sort U 0)\n";
       List.iter
         begin fun (f, (pred, n)) ->
           out ("(declare-fun " ^ f ^ " (" ^ String.concat " " (List.init n (fun _ -> "U")) ^
                  ") " ^ (if pred then "Bool" else "U") ^ ")\n")
         end
         (sorted_bindings smt_hash);
       out (Buffer.contents buf);
       out "(check-sat)\n"
  end;
  clear_hashes ()
