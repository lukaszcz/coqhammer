(* Tests for the index patterns, the templates, the index matcher, the size
   and the clause estimate of Spec_rules.

   A clash eliminates a constructor from an inverse, so a clash the
   declarations do not justify is a direct unsoundness; so is a residual
   equation, a solution or a decomposition that is not a consequence of the
   branch's index equations.  The recorded local equalities and the use of
   dependent injectivity are what reconstruction is told a rule rests on, so
   a missing record hides an assumption. *)

open Coqterms
open Spec_rules

let failures = ref 0

let report label expected actual =
  incr failures;
  Printf.eprintf "FAIL %s: expected %s, got %s\n" label expected actual

let show_outcome o =
  match o with
  | Clash -> "Clash"
  | Match (solved, residual) ->
     "Match ["
     ^ String.concat "; "
         (List.map (fun (y, p) -> y ^ " := " ^ string_of_pat p) solved)
     ^ "] ["
     ^ String.concat "; "
         (List.map
            (fun (t, p) -> string_of_pat t ^ " = " ^ string_of_pat p)
            residual)
     ^ "]"

let check_term label expected actual =
  if expected <> actual then
    report label (string_of_coqterm expected) (string_of_coqterm actual)

let check_pat label expected actual =
  if expected <> actual then
    report label (string_of_pat expected) (string_of_pat actual)

let check_outcome label expected actual =
  if expected <> actual then
    report label (show_outcome expected) (show_outcome actual)

let check_names label expected actual =
  if expected <> actual then
    report label
      ("[" ^ String.concat "; " expected ^ "]")
      ("[" ^ String.concat "; " actual ^ "]")

let check_bool label expected actual =
  if expected <> actual then
    report label (string_of_bool expected) (string_of_bool actual)

(******************************************************************************)
(* Building patterns and branches *)

let c name = Const name
let stuck name = PStuck (Const name)
let zero = PCtor ("O", [], [])
let succ p = PCtor ("S", [], [p])
let nil a = PCtor ("nil", [a], [])
let cons a x l = PCtor ("cons", [a], [x; l])
let existt a b x y = PCtor ("existT", [a; b], [x; y])
let pair a b x y = PCtor ("pair", [a; b], [x; y])
(* the constructors [P : t -> nat -> t] and [Q : t -> t] *)
let ctor_p x y = PCtor ("P", [], [x; y])
let ctor_q x = PCtor ("Q", [], [x])

let ctor_inductive d =
  match d with
  | "O" | "S" -> "nat"
  | "nil" | "cons" -> "list"
  | "existT" -> "sigT"
  | "pair" -> "prod"
  | "P" | "Q" -> "t"
  | _ -> failwith ("ctor_inductive: " ^ d)

let dependent_ctor d = d = "existT"

(* a branch whose fields are [fields] and whose index patterns are
   [indices] *)
let branch fields indices = {
  br_ctor = "c";
  br_telescope = List.map (fun y -> Field (y, Const "$True")) fields;
  br_indices = indices;
  br_spine = None;
  br_recursive = [];
  br_computed = [];
}

let run ?(local_eqs = []) targets br =
  match_indices ~dependent_ctor ~ctor_inductive ~local_eqs ~targets br

let check_match ?local_eqs label targets br expected =
  check_outcome label expected (fst (run ?local_eqs targets br))

(******************************************************************************)
(* term_of_pat *)

let () =
  check_term "term_of_pat of a variable" (Var "x") (term_of_pat (PVar "x"));
  check_term "term_of_pat of a stuck term"
    (App (c "f", Var "n")) (term_of_pat (PStuck (App (c "f", Var "n"))));
  check_term "term_of_pat of a constant constructor" (c "O")
    (term_of_pat zero);
  (* parameters first, then the fields, nested ones by their own spines *)
  check_term "term_of_pat of a constructor"
    (mk_long_app (c "cons")
       [c "nat"; App (c "S", Var "n"); App (c "f", Var "l")])
    (term_of_pat
       (cons (c "nat") (succ (PVar "n")) (PStuck (App (c "f", Var "l")))))

let () =
  check_names "string_of_pat"
    ["PCtor(cons; nat; PVar n, PStuck((f @ l)))"]
    [string_of_pat
       (cons (c "nat") (PVar "n") (PStuck (App (c "f", Var "l"))))]

(******************************************************************************)
(* refresh_template *)

let has_type x ty = App (App (c "$HasType", Var x), ty)
let vec a i = App (App (c "vec", a), i)

(* The template of a family [vec A i] with one constructor, its binders
   named [a] (the parameter), [h] (a proof parameter), [i] (the index formal,
   its guard omitted), [x] (the subject), [n] and [v] (the fields), and the
   binders [z] and [m] inside its payloads; [free] is bound by none of
   them.  Its recursive entries are a field with its index patterns and a
   payload whose patterns are not read. *)
let sample (a, h, i, x, n, v, z, m) = {
  tm_params =
    [Informative (a, Some (has_type a (c "Type")));
     Proof (h, App (c "P", Var a))];
  tm_formals = [Informative (i, None)];
  tm_subject = Some x;
  tm_atom = has_type x (vec (Var a) (Var i));
  tm_branches = [{
    br_ctor = "vcons";
    br_telescope = [
      Field (n, has_type n (c "nat"));
      Field (v, has_type v (vec (Var a) (Var n)));
      Payload (Quant ("!", (z, c "$Any", mk_long_app (c "R") [Var z; Var n])));
      Payload
        (Quant ("?", (m, c "$Any", mk_long_app (c "Q") [Var m; Var "free"])))];
    br_indices =
      [succ (PVar n); cons (Var a) (PVar n) (PStuck (App (c "f", Var n)))];
    br_spine = Some (mk_long_app (c "vcons") [Var a; Var n; Var v]);
    br_recursive =
      [{ re_family = "vec"; re_subject = Some v; re_same_params = true;
         re_indices = Some [PVar n] };
       { re_family = "vec"; re_subject = None; re_same_params = false;
         re_indices = None }];
    br_computed = [v, [n]] }] }

(* The binder names of a template of the shape of [sample]. *)
let names_of tm =
  match tm with
  | { tm_params = [Informative (a, _); Proof (h, _)];
      tm_formals = [Informative (i, _)]; tm_subject = Some x;
      tm_branches =
        [{ br_telescope =
             [Field (n, _); Field (v, _); Payload (Quant (_, (z, _, _)));
              Payload (Quant (_, (m, _, _)))]; _ }]; _ } ->
     (a, h, i, x, n, v, z, m)
  | _ -> failwith "names_of"

let list_of_names (a, h, i, x, n, v, z, m) = [a; h; i; x; n; v; z; m]

let show_formal = function
  | Informative (y, Some g) -> y ^ " : " ^ string_of_coqterm g
  | Informative (y, None) -> y
  | Proof (y, p) -> y ^ " proves " ^ string_of_coqterm p

let show_template tm =
  String.concat " | "
    (List.map show_formal (tm.tm_params @ tm.tm_formals)
     @ [string_of_coqterm tm.tm_atom]
     @ List.concat_map
         (fun br ->
            List.map
              (function
                | Field (y, g) -> y ^ " : " ^ string_of_coqterm g
                | Payload p -> string_of_coqterm p)
              br.br_telescope
            @ List.map string_of_pat br.br_indices
            @ (match br.br_spine with
               | Some t -> [string_of_coqterm t]
               | None -> [])
            @ List.map
                (fun entry ->
                   entry.re_family ^ " "
                   ^ (match entry.re_subject with Some y -> y | None -> "-")
                   ^ (if entry.re_same_params then " same " else " other ")
                   ^ match entry.re_indices with
                     | Some ps -> String.concat ", " (List.map string_of_pat ps)
                     | None -> "?")
                br.br_recursive
            @ List.map (fun (y, ys) -> y ^ " of " ^ String.concat ", " ys)
                br.br_computed)
         tm.tm_branches)

(* The binders of the template are drawn in order, and the names replaced
   consistently everywhere: the guards, the propositions of the proof
   formals, the payloads, the patterns, their parameters and stuck terms,
   the spine, the recursive entries, the fields of computed types and the
   atom.
   The binders inside a payload are refreshed too, the one that hides the
   field [n] apart from it, and a name the template does not bind is kept. *)
let () =
  let original = ("A", "h", "i", "X", "n", "v", "z", "n") in
  reset_unique_id ();
  let refreshed = refresh_template (sample original) in
  let names = names_of refreshed in
  let (a, h, i, x, n, v, z, m) = names in
  check_names "binders drawn in order"
    ["var_A_1"; "var_h_2"; "var_i_3"; "var_X_4"; "var_n_5"; "var_v_6"]
    [a; h; i; x; n; v];
  check_bool "inner binders refreshed" true
    (String.starts_with ~prefix:"var_z_" z
     && String.starts_with ~prefix:"var_n_" m);
  check_bool "refreshed names distinct" true
    (List.length (List.sort_uniq compare (list_of_names names)) = 8);
  let expected = sample names in
  if refreshed <> expected then
    report "consistent renaming" (show_template expected)
      (show_template refreshed);
  let again = names_of (refresh_template (sample original)) in
  check_bool "two refreshes share no name" true
    (List.for_all (fun y -> not (List.mem y (list_of_names names)))
       (list_of_names again))

(* the solution reaches a field, a parameter and a stuck term, and no other
   variable *)
let () =
  check_pat "subst_pat"
    (cons (App (c "B", c "k")) (succ (stuck "k"))
       (PStuck (mk_long_app (c "f") [c "k"; Var "m"])))
    (subst_pat "n" (stuck "k")
       (cons (App (c "B", Var "n")) (succ (PVar "n"))
          (PStuck (mk_long_app (c "f") [Var "n"; Var "m"]))))

(* Patterns of different shapes are compared by their terms. *)
let () =
  check_match "identity of a constructor and a stuck term"
    [PStuck (App (c "S", c "a"))] (branch [] [succ (stuck "a")])
    (Match ([], []));
  check_match "identity of a variable and a stuck term" [PVar "i"]
    (branch [] [PStuck (Var "i")]) (Match ([], []))

(******************************************************************************)
(* Fields *)

let () =
  check_match "bare field solved" [stuck "k"] (branch ["n"] [PVar "n"])
    (Match (["n", stuck "k"], []))

(* [(n, n)] at [(i, j)] solves [n := i] once and then compares [i] with [j] *)
let () =
  check_match "repeated field" [PVar "i"; PVar "j"]
    (branch ["n"] [PVar "n"; PVar "n"])
    (Match (["n", PVar "i"], [PVar "j", PVar "i"]))

(* the second [j = i] is the pair compared already, so it is dropped *)
let () =
  check_match "repeated residual kept once" [PVar "i"; PVar "j"; PVar "j"]
    (branch ["n"] [PVar "n"; PVar "n"; PVar "n"])
    (Match (["n", PVar "i"], [PVar "j", PVar "i"]))

(* a variable that is not a field of the branch is rigid *)
let () =
  check_match "variable that is not a field" [stuck "k"]
    (branch [] [PVar "n"])
    (Match ([], [stuck "k", PVar "n"]))

(******************************************************************************)
(* Constructors *)

let () =
  check_match "distinct constructors clash" [succ (stuck "k")]
    (branch [] [zero]) Clash;
  check_match "clash at depth 2" [succ zero]
    (branch ["n"] [succ (succ (PVar "n"))]) Clash;
  check_match "injectivity at depth 2" [succ (succ (PVar "k"))]
    (branch ["n"] [succ (succ (PVar "n"))])
    (Match (["n", PVar "k"], []))

(* Two constructors of different inductives cannot meet at one position of
   well-typed inputs; the matcher keeps the equation rather than refute the
   branch.  The same two names, read as constructors of one inductive,
   clash. *)
let () =
  check_match "constructors of different inductives" [zero]
    (branch [] [nil (c "A")])
    (Match ([], [zero, nil (c "A")]));
  check_outcome "constructors read as of one inductive" Clash
    (fst (match_indices ~dependent_ctor ~ctor_inductive:(fun _ -> "nat")
            ~local_eqs:[] ~targets:[zero] (branch [] [nil (c "A")])))

(* A rigid variable against a constructor is the equation that demands a
   split. *)
let () =
  check_match "variable against a constructor" [PVar "k"]
    (branch ["n"] [succ (PVar "n")])
    (Match ([], [PVar "k", succ (PVar "n")]))

let () =
  let f_n = PStuck (App (c "f", Var "n")) in
  check_match "stuck pattern" [zero] (branch ["n"] [f_n])
    (Match ([], [zero, f_n]));
  check_match "stuck target" [PStuck (App (c "g", c "a"))]
    (branch ["n"] [succ (PVar "n")])
    (Match ([], [PStuck (App (c "g", c "a")), succ (PVar "n")]))

(* Equal constructors at different parameters: the equation is kept whole,
   and the fields are not compared, which would have solved [x] and
   clashed at [l]. *)
let () =
  check_match "parameter mismatch" [cons (c "A") (stuck "a") zero]
    (branch ["x"; "l"] [cons (c "B") (PVar "x") (succ (PVar "l"))])
    (Match ([],
            [cons (c "A") (stuck "a") zero,
             cons (c "B") (PVar "x") (succ (PVar "l"))]))

(******************************************************************************)
(* Local equalities *)

(* The same index terms in two scopes; only the second has [e : A = B], so
   only there are the fields compared. *)
let () =
  let targets = [cons (c "A") (stuck "a") (stuck "l")] in
  let br = branch ["x"; "l0"] [cons (c "B") (PVar "x") (PVar "l0")] in
  let (outcome, used) = run targets br in
  check_outcome "scope without the parameter equality"
    (Match ([], [List.hd targets, List.hd br.br_indices])) outcome;
  check_names "scope without the parameter equality: used" [] used.local_eqs;
  let local_eqs = ["e", stuck "A", stuck "B"; "e2", stuck "C", zero] in
  let (outcome, used) = run ~local_eqs targets br in
  check_outcome "scope with the parameter equality"
    (Match (["x", stuck "a"; "l0", stuck "l"], [])) outcome;
  check_names "scope with the parameter equality: used" ["e"] used.local_eqs;
  let (_, used) = run ~local_eqs:["e", stuck "B", stuck "A"] targets br in
  check_names "parameter equality in the other orientation" ["e"]
    used.local_eqs

(* A stuck target continues at the constructor a local equality gives it, in
   either orientation. *)
let () =
  let br = branch ["n"] [succ (PVar "n")] in
  let (outcome, used) =
    run ~local_eqs:["e", stuck "k", succ (stuck "m")] [stuck "k"] br in
  check_outcome "stuck target through a local equality"
    (Match (["n", stuck "m"], [])) outcome;
  check_names "stuck target through a local equality: used" ["e"]
    used.local_eqs;
  let (_, used) =
    run ~local_eqs:["e", succ (stuck "m"), stuck "k"] [stuck "k"] br in
  check_names "local equality in the other orientation" ["e"] used.local_eqs

(* A local equality consulted in a trial that then clashes is recorded: at
   the position itself, and for a parameter before the fields clash. *)
let () =
  let (outcome, used) =
    run ~local_eqs:["e", stuck "k", zero] [stuck "k"]
      (branch ["n"] [succ (PVar "n")]) in
  check_outcome "clash through a local equality" Clash outcome;
  check_names "clash through a local equality: used" ["e"] used.local_eqs;
  let (outcome, used) =
    run ~local_eqs:["e", stuck "A", stuck "B"]
      [cons (c "A") zero (stuck "l")]
      (branch ["n"; "l0"] [cons (c "B") (succ (PVar "n")) (PVar "l0")]) in
  check_outcome "clash after a parameter equality" Clash outcome;
  check_names "clash after a parameter equality: used" ["e"] used.local_eqs

(******************************************************************************)
(* Dependent fields *)

(* [mkJ : forall n (x : B (f n)), R (f n) x -> J (f n) x] at [h : J k y]:
   the stuck index leaves [k = f(n)] and the field [x] is solved by [y]. *)
let () =
  let f_n = PStuck (App (c "f", Var "n")) in
  let br = {
    br_ctor = "mkJ";
    br_telescope =
      [Field ("n", App (c "Nat", Var "n"));
       Field ("x", mk_hastype (Var "x") (App (c "B", App (c "f", Var "n"))));
       Payload (mk_long_app (c "R") [App (c "f", Var "n"); Var "x"])];
    br_indices = [f_n; PVar "x"];
    br_spine = None;
    br_recursive = [];
    br_computed = [];
  } in
  check_match "dependent-field family" [stuck "k"; stuck "y"] br
    (Match (["x", stuck "y"], [stuck "k", f_n]))

let () =
  let sigma = existt (c "nat") (c "P") in
  let (outcome, used) =
    run [sigma (stuck "a") (stuck "b")]
      (branch ["n"; "x"] [sigma (PVar "n") (PVar "x")]) in
  check_outcome "existT decomposed"
    (Match (["n", stuck "a"; "x", stuck "b"], [])) outcome;
  check_bool "existT decomposed: dependent injectivity" true
    used.dependent_injectivity;
  let prod = pair (c "nat") (c "nat") in
  let (_, used) =
    run [prod (stuck "a") (stuck "b")]
      (branch ["n"; "x"] [prod (PVar "n") (PVar "x")]) in
  check_bool "pair decomposed: no dependent injectivity" false
    used.dependent_injectivity;
  let (_, used) =
    run [existt (c "nat") (c "Q") (stuck "a") (stuck "b")]
      (branch ["n"; "x"] [sigma (PVar "n") (PVar "x")]) in
  check_bool "existT not decomposed: no dependent injectivity" false
    used.dependent_injectivity;
  let (_, used) =
    run [sigma (stuck "a") (stuck "b")] (branch ["s"] [PVar "s"]) in
  check_bool "existT solved whole: no dependent injectivity" false
    used.dependent_injectivity

(******************************************************************************)
(* Solutions applied to what follows and to what came before *)

let () =
  check_match "solution inside a later stuck term"
    [stuck "a"; PStuck (App (c "f", c "a"))]
    (branch ["n"] [PVar "n"; PStuck (App (c "f", Var "n"))])
    (Match (["n", stuck "a"], []));
  check_match "solution inside an earlier residual"
    [stuck "b"; stuck "a"]
    (branch ["n"] [PStuck (App (c "f", Var "n")); PVar "n"])
    (Match (["n", stuck "a"], [stuck "b", PStuck (App (c "f", c "a"))]));
  check_match "solution inside a later parameter"
    [stuck "a"; nil (App (c "B", c "a"))]
    (branch ["n"] [PVar "n"; nil (App (c "B", Var "n"))])
    (Match (["n", stuck "a"], []))

(******************************************************************************)
(* Rigid patterns on the pattern side *)

(* After [n := S m] or [n := k] the second position compares two rigid
   patterns, and the rules apply to it up to orientation. *)
let () =
  let br = branch ["n"] [PVar "n"; PVar "n"] in
  List.iter
    begin fun (label, targets) ->
      let (outcome, used) = run ~local_eqs:["e", stuck "k", zero] targets br in
      check_outcome label Clash outcome;
      check_names (label ^ ": used") ["e"] used.local_eqs
    end
    ["rigid stuck target against a constructor", [succ (stuck "m"); stuck "k"];
     "rigid stuck pattern against a constructor",
     [stuck "k"; succ (stuck "m")]];
  check_match "rigid variable target against a constructor"
    [succ (stuck "m"); PVar "i"] br
    (Match (["n", succ (stuck "m")], [PVar "i", succ (stuck "m")]));
  check_match "rigid variable pattern against a constructor"
    [PVar "i"; succ (stuck "m")] br
    (Match (["n", PVar "i"], [PVar "i", succ (stuck "m")]))

(* A residual that a solution changes is compared again; one it leaves
   alone stays where it is, so the residuals are in the order of their last
   comparison. *)
let () =
  let b x = App (c "B", x) in
  check_match "residual compared again after a solution"
    [cons (b (c "a")) zero (stuck "l"); stuck "a"]
    (branch ["n"; "x"; "l0"]
       [cons (b (Var "n")) (succ (PVar "x")) (PVar "l0"); PVar "n"])
    Clash;
  check_match "residual deleted after a solution" [nil (b (c "a")); stuck "a"]
    (branch ["n"] [nil (b (Var "n")); PVar "n"])
    (Match (["n", stuck "a"], []));
  check_match "residuals in the order of their last comparison"
    [PVar "i"; PVar "k"; PVar "j"; stuck "a"; PVar "k2"]
    (branch ["n"]
       [succ (PVar "n"); succ (stuck "b"); succ (succ (PVar "n")); PVar "n";
        succ (stuck "c")])
    (Match (["n", stuck "a"],
            [PVar "k", succ (stuck "b"); PVar "i", succ (stuck "a");
             PVar "j", succ (succ (stuck "a")); PVar "k2", succ (stuck "c")]));
  check_match "field under a constructor, then bare" [PVar "i"; PVar "j"]
    (branch ["n"] [succ (PVar "n"); PVar "n"])
    (Match (["n", PVar "j"], [PVar "i", succ (PVar "j")]))

(******************************************************************************)
(* The record of local equalities *)

let () =
  let local_eqs =
    ["e2", stuck "k2", succ (stuck "m2"); "e1", stuck "k1", succ (stuck "m1")]
  in
  let br =
    branch ["n"; "p"; "q"] [succ (PVar "n"); succ (PVar "p"); succ (PVar "q")]
  in
  let (_, used) = run ~local_eqs [stuck "k2"; stuck "k1"; stuck "k2"] br in
  check_names "each equality once, in the order of first use" ["e2"; "e1"]
    used.local_eqs;
  let (_, used) = run ~local_eqs [stuck "k1"; stuck "k2"; stuck "k1"] br in
  check_names "order of first use, not of the list" ["e1"; "e2"]
    used.local_eqs

(* The walk goes on past a clash, so both clashes are on record. *)
let () =
  let (outcome, used) =
    run ~local_eqs:["e1", stuck "k1", zero; "e2", stuck "k2", zero]
      [stuck "k1"; stuck "k2"]
      (branch ["n"; "p"] [succ (PVar "n"); succ (PVar "p")]) in
  check_outcome "two clashes" Clash outcome;
  check_names "two clashes: used" ["e1"; "e2"] used.local_eqs

(* A replacement whose constructor then differs in its parameters leaves
   the equation of the two constructors, and the replacement is on
   record. *)
let () =
  let (outcome, used) =
    run ~local_eqs:["e", stuck "k", nil (c "A")] [stuck "k"]
      (branch [] [nil (c "B")]) in
  check_outcome "replacement, then a parameter mismatch"
    (Match ([], [nil (c "A"), nil (c "B")])) outcome;
  check_names "replacement, then a parameter mismatch: used" ["e"]
    used.local_eqs

(* Equal constructors with different numbers of fields are a residual; the
   equality that identified their parameters is not on record. *)
let () =
  let short = PCtor ("cons", [c "A"], [stuck "a"]) in
  let br = branch ["x"; "l0"] [cons (c "B") (PVar "x") (PVar "l0")] in
  let (outcome, used) = run ~local_eqs:["e", stuck "A", stuck "B"] [short] br in
  check_outcome "field counts differ"
    (Match ([], [short, List.hd br.br_indices])) outcome;
  check_names "field counts differ: used" [] used.local_eqs

(* Replacements follow chains of equalities that end, and not those that
   lead back to the term they replace. *)
let () =
  let local_eqs =
    ["e1", stuck "k", succ (stuck "k2"); "e2", succ zero, stuck "k2"] in
  let (outcome, used) =
    run ~local_eqs [stuck "k"] (branch ["n"] [succ (succ (succ (PVar "n")))])
  in
  check_outcome "chain of replacements" Clash outcome;
  check_names "chain of replacements: used" ["e1"; "e2"] used.local_eqs;
  let local_eqs = ["e1", stuck "k", succ (stuck "a"); "e2", stuck "a",
                   succ (stuck "a")] in
  let (outcome, used) =
    run ~local_eqs [stuck "k"] (branch ["n"] [succ (succ (PVar "n"))]) in
  check_outcome "chain into a cycle"
    (Match ([], [stuck "a", succ (PVar "n")])) outcome;
  check_names "chain into a cycle: used" ["e1"] used.local_eqs;
  let local_eqs =
    ["e1", stuck "a", ctor_p (ctor_q (stuck "a")) zero;
     "e2", stuck "c", ctor_q (ctor_p (stuck "c") zero)] in
  let pc = ctor_p (stuck "c") zero in
  let (outcome, used) =
    run ~local_eqs [pc; stuck "a"] (branch ["n"] [PVar "n"; PVar "n"]) in
  check_outcome "cycle through both sides"
    (Match (["n", pc], [stuck "a", pc])) outcome;
  check_names "cycle through both sides: used" [] used.local_eqs

(* With [ea_i : a_i = ((a_(i+1), a_(i+1)), (a_(i+1), a_(i+1)))] and the same
   [eb_i] for [b_i], both sides of [b_0 = (a_0, a_0)] unfold through the
   chains, and 4 ^ depth paths lead to the one residual
   [b_depth = (a_depth, a_depth)].  Each pair is compared once, so the
   residual is kept once. *)
let () =
  let depth = 6 in
  let prod = pair (c "T") (c "T") in
  let a i = stuck ("a" ^ string_of_int i)
  and b i = stuck ("b" ^ string_of_int i) in
  let quad x = prod (prod x x) (prod x x) in
  let local_eqs =
    List.concat_map
      (fun i ->
         ["ea" ^ string_of_int i, a i, quad (a (i + 1));
          "eb" ^ string_of_int i, b i, quad (b (i + 1))])
      (List.init depth Fun.id)
  in
  let (outcome, used) =
    run ~local_eqs [prod (a 0) (a 0); b 0]
      (branch ["n"] [PVar "n"; PVar "n"]) in
  check_outcome "doubling chains"
    (Match (["n", prod (a 0) (a 0)], [b depth, prod (a depth) (a depth)]))
    outcome;
  check_names "doubling chains: used"
    (List.concat_map
       (fun i -> ["eb" ^ string_of_int i; "ea" ^ string_of_int i])
       (List.init depth Fun.id))
    used.local_eqs

(******************************************************************************)
(* Inputs that violate the preconditions *)

let check_rejected label f =
  match f () with
  | exception Hammer_lib.Hammer_errors.HammerError _ -> ()
  | _ -> report label "HammerError" "a result"

let () =
  let br = branch ["n"] [PVar "n"] in
  let n_in = PStuck (App (c "f", Var "n")) in
  check_rejected "fewer targets than indices" (fun () -> run [] br);
  check_rejected "more targets than indices"
    (fun () -> run [stuck "a"; stuck "b"] br);
  check_rejected "field as a target" (fun () -> run [PVar "n"] br);
  check_rejected "field in a stuck target" (fun () -> run [n_in] br);
  check_rejected "field in a parameter of a target"
    (fun () -> run [nil (Var "n")] br);
  check_rejected "field in the left side of a local equality"
    (fun () -> run ~local_eqs:["e", n_in, zero] [stuck "a"] br);
  check_rejected "field in the right side of a local equality"
    (fun () -> run ~local_eqs:["e", stuck "k", succ (PVar "n")] [stuck "a"]
                 br)

(******************************************************************************)
(* A branch at targets *)

(* A template with the informative index formals [i] and [j] and the proof
   formal [h] between them, and a branch whose pieces mention the formals
   through lifted symbols: the guards, a payload under a binder [z], the
   index patterns, the spine and the patterns of a recursive entry. *)
let lifted args = mk_long_app (c "$_lift_") args

let formal_template br = {
  tm_params = [];
  tm_formals =
    [Informative ("i", None); Proof ("h", c "$True"); Informative ("j", None)];
  tm_subject = Some "X";
  tm_atom = has_type "X" (mk_long_app (c "fam") [Var "i"; Var "j"]);
  tm_branches = [br] }

let formal_branch = {
  br_ctor = "d";
  br_telescope =
    [Field ("f", has_type "f" (lifted [Var "i"; Var "j"]));
     Field ("y", has_type "y" (lifted [Var "i"; Var "j"; Var "f"]));
     Payload (mk_forall "z" type_any
                (mk_long_app (c "R") [Var "z"; Var "i"; Var "y"]))];
  br_indices = [PStuck (lifted [Var "i"; Var "j"; Var "f"]); PVar "y"];
  br_spine = Some (mk_long_app (c "d") [lifted [Var "j"]; Var "f"; Var "y"]);
  br_recursive =
    [{ re_family = "fam"; re_subject = Some "y"; re_same_params = true;
       re_indices = Some [PStuck (lifted [Var "i"]); PVar "j"] }];
  br_computed = ["y", ["f"]] }

let mentions_formal t = var_occurs "i" t || var_occurs "j" t

(* The terms of the targets replace the informative formals everywhere, the
   binder [z] of the payload renamed apart from the target [z], a [PVar] of
   a formal replaced by its target, and the fields kept. *)
let () =
  let k = succ (stuck "k") in
  let tm = formal_template formal_branch in
  let br = branch_at_targets tm ~targets:[PVar "z"; k] formal_branch in
  let ty args = lifted (Var "z" :: term_of_pat k :: args) in
  (match br.br_telescope with
   | [Field ("f", gf); Field ("y", gy);
      Payload (Quant ("!", (z', _, App (App (App (Const "R", Var z''), r),
                                        _))))] ->
      check_term "at targets: guard" (has_type "f" (ty [])) gf;
      check_term "at targets: dependent guard"
        (has_type "y" (ty [Var "f"])) gy;
      check_bool "at targets: binder renamed" true (z' <> "z" && z' = z'');
      check_term "at targets: target free under the binder" (Var "z") r
   | _ -> report "at targets: telescope" "two fields and a payload"
            (show_template (formal_template br)));
  check_bool "at targets: index patterns" true
    (br.br_indices = [PStuck (ty [Var "f"]); PVar "y"]);
  check_bool "at targets: spine" true
    (br.br_spine
     = Some (mk_long_app (c "d") [lifted [term_of_pat k]; Var "f"; Var "y"]));
  check_bool "at targets: recursive entry" true
    (br.br_recursive
     = [{ re_family = "fam"; re_subject = Some "y"; re_same_params = true;
          re_indices = Some [PStuck (lifted [Var "z"]); k] }]);
  check_bool "at targets: computed fields kept" true
    (br.br_computed = ["y", ["f"]]);
  match
    (branch_at_targets tm ~targets:[PVar "j"; PVar "i"] formal_branch)
      .br_telescope
  with
  | Field (_, g) :: _ ->
     check_term "at targets: formals substituted at once"
       (has_type "f" (lifted [Var "j"; Var "i"])) g
  | _ -> report "at targets: formals substituted at once" "a field" "none"

(* A target count other than that of the informative formals, and a target
   that mentions a field, are rejected. *)
let () =
  let tm = formal_template formal_branch in
  check_rejected "at targets: too few targets" (fun () ->
    branch_at_targets tm ~targets:[stuck "a"] formal_branch);
  check_rejected "at targets: a target of a proof formal"
    (fun () -> branch_at_targets tm ~targets:[stuck "a"; stuck "h"; stuck "b"]
                 formal_branch);
  check_rejected "at targets: a field as a target" (fun () ->
    branch_at_targets tm ~targets:[stuck "a"; PVar "f"] formal_branch);
  check_rejected "at targets: a field in a target" (fun () ->
    branch_at_targets tm ~targets:[PStuck (App (c "g", Var "y")); stuck "a"]
      formal_branch)

(* Matched at targets of its own, the branch gives an alternative with no
   formal free only once it is at those targets. *)
let () =
  let tm = formal_template formal_branch in
  let targets = [succ (stuck "k"); PVar "m"] in
  let formula br =
    match run targets br with
    | (Match (solved, residual), _) ->
       formula_of_alternative
         (alternative ~subject:(Some "X") br solved residual)
    | (Clash, _) -> c "Clash"
  in
  check_bool "at targets: no formal free" false
    (mentions_formal
       (formula (branch_at_targets tm ~targets formal_branch)));
  check_bool "formals free in the branch as it is" true
    (mentions_formal (formula formal_branch))

(******************************************************************************)
(* The order of the positions *)

(* The equations of a result: the solutions as equations, and the
   residuals. *)
let equations outcome =
  match outcome with
  | Clash -> []
  | Match (solved, residual) ->
     List.map (fun (y, p) -> (PVar y, p)) solved @ residual

let rec subpatterns p =
  match p with
  | PCtor (_, _, fs) -> p :: List.concat_map subpatterns fs
  | _ -> [p]

(* whether [a = b] follows from [eqs] by symmetry, transitivity and
   congruence of constructors *)
let implied eqs (a, b) =
  let universe =
    List.sort_uniq compare
      (List.concat_map (fun (l, r) -> subpatterns l @ subpatterns r)
         ((a, b) :: eqs))
  in
  (* each pattern of the universe with the representative of its class *)
  let find classes x = List.assoc x classes in
  let merge classes x y =
    let rx = find classes x and ry = find classes y in
    List.map (fun (z, r) -> (z, if r = ry then rx else r)) classes
  in
  let congruent classes x y =
    match x, y with
    | PCtor (d, qs, fs), PCtor (d', qs', fs') ->
       d = d' && qs = qs' && List.compare_lengths fs fs' = 0
       && List.for_all2 (fun f f' -> find classes f = find classes f') fs fs'
    | _ -> false
  in
  let rec close classes =
    let unmerged =
      List.concat_map (fun x -> List.map (fun y -> (x, y)) universe) universe
      |> List.find_opt
           (fun (x, y) ->
              find classes x <> find classes y && congruent classes x y)
    in
    match unmerged with
    | Some (x, y) -> close (merge classes x y)
    | None -> classes
  in
  let classes =
    close
      (List.fold_left (fun classes (l, r) -> merge classes l r)
         (List.map (fun x -> (x, x)) universe) eqs)
  in
  find classes a = find classes b

let rec bare_fields fields p =
  match p with
  | PVar y when List.mem y fields -> [y]
  | PCtor (_, _, ps) -> List.concat_map (bare_fields fields) ps
  | _ -> []

let rec permutations l =
  match l with
  | [] -> [[]]
  | _ ->
     List.concat_map
       (fun x ->
          List.map (fun p -> x :: p)
            (permutations (List.filter (( <> ) x) l)))
       l

(* Permuting the positions gives a result that agrees on a clash, on the
   equalities used and on dependent injectivity, and whose equations
   together with the equalities used imply the original ones and back;
   where no field occurs twice as a bare variable, the solutions and
   residuals are the same up to order. *)
let check_permutations ?(local_eqs = []) label targets fields indices =
  let br = branch fields indices in
  let (outcome, used) = run ~local_eqs targets br in
  let sort l = List.sort compare l in
  let used_equations used =
    List.filter_map
      (fun (e, l, r) -> if List.mem e used.local_eqs then Some (l, r) else None)
      local_eqs
  in
  let bare = List.concat_map (bare_fields fields) indices in
  let exact = List.length (List.sort_uniq compare bare) = List.length bare in
  List.iter
    begin fun perm ->
      let permute l = List.map (List.nth l) perm in
      let (outcome', used') =
        run ~local_eqs (permute targets)
          { br with br_indices = permute indices }
      in
      let same_equations =
        match outcome, outcome' with
        | Clash, Clash -> true
        | Match (s, r), Match (s', r') when exact ->
           sort s = sort s' && sort r = sort r'
        | Match _, Match _ ->
           let eqs = equations outcome @ used_equations used
           and eqs' = equations outcome' @ used_equations used' in
           List.for_all (implied eqs) eqs' && List.for_all (implied eqs') eqs
        | _ -> false
      in
      let label =
        label ^ " permuted by ["
        ^ String.concat " " (List.map string_of_int perm) ^ "]"
      in
      if not same_equations then
        report label (show_outcome outcome) (show_outcome outcome');
      check_names (label ^ ": used") (sort used.local_eqs)
        (sort used'.local_eqs);
      check_bool (label ^ ": dependent injectivity")
        used.dependent_injectivity used'.dependent_injectivity
    end
    (permutations (List.init (List.length targets) Fun.id))

let () =
  let nn = [PVar "n"; PVar "n"] in
  let b x = App (c "B", x) in
  let f_n = PStuck (App (c "f", Var "n")) in
  let sigma = existt (c "nat") (c "P") in
  let prod = pair (c "nat") (c "nat") in
  check_permutations "rigid stuck against a constructor"
    ~local_eqs:["e", stuck "k", zero] [succ (stuck "m"); stuck "k"] ["n"] nn;
  check_permutations "rigid variable against a constructor"
    [succ (stuck "m"); PVar "i"] ["n"] nn;
  check_permutations "repeated field at variables" [PVar "i"; PVar "j"] ["n"]
    nn;
  check_permutations "residual compared again"
    [cons (b (c "a")) zero (stuck "l"); stuck "a"] ["n"; "x"; "l0"]
    [cons (b (Var "n")) (succ (PVar "x")) (PVar "l0"); PVar "n"];
  check_permutations "residual deleted" [nil (b (c "a")); stuck "a"] ["n"]
    [nil (b (Var "n")); PVar "n"];
  check_permutations "field under a constructor, then bare"
    [PVar "i"; PVar "j"] ["n"] [succ (PVar "n"); PVar "n"];
  check_permutations "field through a replacement"
    ~local_eqs:["e", stuck "b", succ (stuck "c")] [stuck "b"; stuck "a"] ["n"]
    [succ (PVar "n"); PVar "n"];
  check_permutations "a replacement inside a rigid comparison"
    ~local_eqs:["e", stuck "k", zero]
    [prod zero (stuck "m"); prod (stuck "k") (stuck "m'")] ["n"] nn;
  check_permutations "a field solved through a replacement, then compared"
    ~local_eqs:["e", stuck "k", succ zero] [stuck "k"; stuck "k"] ["n"]
    [succ (PVar "n"); PVar "n"];
  check_permutations "equalities once, in the order of first use"
    ~local_eqs:["e2", stuck "k2", succ (stuck "m2");
                "e1", stuck "k1", succ (stuck "m1")]
    [stuck "k2"; stuck "k1"; stuck "k2"] ["n"; "p"; "q"]
    [succ (PVar "n"); succ (PVar "p"); succ (PVar "q")];
  check_permutations "two clashes"
    ~local_eqs:["e1", stuck "k1", zero; "e2", stuck "k2", zero]
    [stuck "k1"; stuck "k2"] ["n"; "p"] [succ (PVar "n"); succ (PVar "p")];
  check_permutations "dependent-field family" [stuck "k"; stuck "y"]
    ["n"; "x"] [f_n; PVar "x"];
  check_permutations "existT and its first field"
    [sigma (stuck "a") (stuck "b"); stuck "a"] ["n"; "x"]
    [sigma (PVar "n") (PVar "x"); PVar "n"];
  check_permutations "solution inside a later stuck term"
    [stuck "a"; PStuck (App (c "f", c "a"))] ["n"] [PVar "n"; f_n];
  check_permutations "solution inside an earlier residual"
    [stuck "b"; stuck "a"] ["n"] [f_n; PVar "n"];
  check_permutations "solution inside a later parameter"
    [stuck "a"; nil (b (c "a"))] ["n"] [PVar "n"; nil (b (Var "n"))];
  check_permutations "solution inside stuck terms"
    [stuck "b"; stuck "a"; PStuck (App (c "f", c "a"))] ["n"]
    [f_n; PVar "n"; f_n];
  check_permutations "solution inside a parameter"
    [stuck "a"; nil (b (c "a")); PVar "i"] ["n"]
    [PVar "n"; nil (b (Var "n")); succ (stuck "c")];
  check_permutations "cycle through both sides"
    ~local_eqs:["e1", stuck "a", ctor_p (ctor_q (stuck "a")) zero;
                "e2", stuck "c", ctor_q (ctor_p (stuck "c") zero)]
    [ctor_p (stuck "c") zero; stuck "a"] ["n"] nn

(* A field met by three targets is compared from the first of them only, so
   here the order decides whether the clash through [e] is found. *)
let () =
  let br = branch ["n"] [PVar "n"; PVar "n"; PVar "n"] in
  let local_eqs = ["e", stuck "k", zero] in
  check_match ~local_eqs "three targets of a field, first through e"
    [stuck "k"; stuck "k'"; succ (stuck "m")] br Clash;
  check_match ~local_eqs "three targets of a field, first not through e"
    [stuck "k'"; stuck "k"; succ (stuck "m")] br
    (Match (["n", stuck "k'"],
            [stuck "k", stuck "k'"; stuck "k'", succ (stuck "m")]))

(******************************************************************************)
(* Alternatives and rules *)

let nat_guard x = has_type x (c "nat")

let show_link = function
  | Witness y -> "? " ^ y
  | Conjunct t -> string_of_coqterm t

let show_alternative alt =
  "[" ^ String.concat "; " (List.map show_link alt.alt_links) ^ "] ["
  ^ String.concat "; " (List.map string_of_coqterm alt.alt_equations) ^ "]"

let check_alternative label expected actual =
  if expected <> actual then
    report label (show_alternative expected) (show_alternative actual)

(* [pack : forall n, nat -> nat -> P n -> packet n], its fields [n], [x],
   [y] and its payload *)
let packet = {
  br_ctor = "pack";
  br_telescope =
    [Field ("n", nat_guard "n"); Field ("x", nat_guard "x");
     Field ("y", nat_guard "y"); Payload (App (c "P", Var "n"))];
  br_indices = [PVar "n"];
  br_spine = Some (mk_long_app (c "pack") [Var "n"; Var "x"; Var "y"]);
  br_recursive = [];
  br_computed = [];
}

(* At the index formal [i] the field [n] is solved: no witness and no
   equation for it, its guard stated at [i] in its place, and [i] in the
   payload and the spine. *)
let () =
  let (outcome, _) = run [PVar "i"] packet in
  check_outcome "packet at its formal" (Match (["n", PVar "i"], [])) outcome;
  let alt = alternative ~subject:(Some "X") packet ["n", PVar "i"] [] in
  check_alternative "packet solved"
    { alt_links =
        [Conjunct (nat_guard "i"); Witness "x"; Conjunct (nat_guard "x");
         Witness "y"; Conjunct (nat_guard "y");
         Conjunct (App (c "P", Var "i"))];
      alt_equations =
        [mk_eq (Var "X") (mk_long_app (c "pack") [Var "i"; Var "x"; Var "y"])] }
    alt;
  check_term "packet solved: formula"
    (mk_and (nat_guard "i")
       (mk_exists "x" type_any
          (mk_and (nat_guard "x")
             (mk_exists "y" type_any
                (mk_and (nat_guard "y")
                   (mk_and (App (c "P", Var "i"))
                      (mk_eq (Var "X")
                         (mk_long_app (c "pack")
                            [Var "i"; Var "x"; Var "y"]))))))))
    (formula_of_alternative alt)

(* The match that states every index equation gives each field a witness,
   its guard after it, and the equations after the payloads. *)
let () =
  let alt = alternative ~subject:(Some "X") packet [] [PVar "i", PVar "n"] in
  check_term "packet unsimplified: formula"
    (mk_exists "n" type_any
       (mk_and (nat_guard "n")
          (mk_exists "x" type_any
             (mk_and (nat_guard "x")
                (mk_exists "y" type_any
                   (mk_and (nat_guard "y")
                      (mk_and (App (c "P", Var "n"))
                         (mk_and (mk_eq (Var "i") (Var "n"))
                            (mk_eq (Var "X")
                               (mk_long_app (c "pack")
                                  [Var "n"; Var "x"; Var "y"]))))))))))
    (formula_of_alternative alt)

(* The residual equations are stated last first, so that a match with
   nothing solved at the formals is the match that states every index
   equation; with no equation the alternative ends in [$True]. *)
let () =
  let mul = PStuck (mk_long_app (c "mul") [Var "n"; Var "m"]) in
  let add = succ (PStuck (mk_long_app (c "add") [Var "n"; Var "m"])) in
  let stepv = branch ["n"; "m"] [mul; add] in
  let targets = [PVar "i"; PVar "j"] in
  let (outcome, _) = run targets stepv in
  check_outcome "stuck indices" (Match ([], [PVar "i", mul; PVar "j", add]))
    outcome;
  (match outcome with
   | Match (solved, residual) ->
      check_alternative "stuck indices: nothing solved"
        (alternative ~subject:None stepv [] (List.combine targets [mul; add]))
        (alternative ~subject:None stepv solved residual)
   | Clash -> ());
  check_alternative "equations last first"
    { alt_links =
        [Witness "n"; Conjunct (c "$True"); Witness "m"; Conjunct (c "$True")];
      alt_equations =
        [mk_eq (Var "j") (term_of_pat add); mk_eq (Var "i") (term_of_pat mul)] }
    (alternative ~subject:None stepv [] [PVar "i", mul; PVar "j", add]);
  check_term "no equation" (mk_and (c "$True") (c "$True"))
    (formula_of_alternative
       (alternative ~subject:None (branch ["n"] [PVar "n"]) ["n", PVar "i"]
          []));
  check_term "nothing at all" (c "$True")
    (formula_of_alternative { alt_links = []; alt_equations = [] })

(* A repeated index: one solution, and the equation of the two formals. *)
let () =
  let rep = branch ["n"] [PVar "n"; PVar "n"] in
  match run [PVar "i"; PVar "j"] rep with
  | (Match (solved, residual), _) ->
     check_alternative "repeated index"
       { alt_links = [Conjunct (c "$True")];
         alt_equations = [mk_eq (Var "j") (Var "i")] }
       (alternative ~subject:None rep solved residual)
  | (Clash, _) -> report "repeated index" "a match" "Clash"

(* A conjunct that the solution turns into an equation of two equal terms is
   dropped; one that was such an equation already is kept, and so is the
   guard of a solved field.  A residual of two equal terms is dropped. *)
let () =
  let br = {
    (branch ["n"] [PVar "n"]) with
    br_telescope =
      [Field ("n", nat_guard "n"); Payload (mk_eq (Var "n") (Var "i"));
       Payload (mk_eq (c "O") (c "O"))] } in
  check_alternative "identity dropped"
    { alt_links = [Conjunct (nat_guard "i"); Conjunct (mk_eq (c "O") (c "O"))];
      alt_equations = [] }
    (alternative ~subject:None br ["n", PVar "i"] [PVar "j", PVar "j"])

(* [mkJ] at the formals [i] and [j]: [x] is solved by [j] and has no
   witness; the residual [i = f(n)] stays with the witness [n], which serves
   the guards, the payload and the equation. *)
let () =
  let f n = App (c "f", n) in
  let br = {
    (branch ["n"; "x"] [PStuck (f (Var "n")); PVar "x"]) with
    br_ctor = "mkJ";
    br_telescope =
      [Field ("n", nat_guard "n");
       Field ("x", has_type "x" (App (c "B", f (Var "n"))));
       Payload (mk_long_app (c "R") [f (Var "n"); Var "x"])] } in
  match run [PVar "i"; PVar "j"] br with
  | (Match (solved, residual), _) ->
     let alt = alternative ~subject:None br solved residual in
     check_term "dependent field solved"
       (mk_exists "n" type_any
          (mk_and (nat_guard "n")
             (mk_and (has_type "j" (App (c "B", f (Var "n"))))
                (mk_and (mk_long_app (c "R") [f (Var "n"); Var "j"])
                   (mk_eq (Var "i") (f (Var "n")))))))
       (formula_of_alternative alt)
  | (Clash, _) -> report "dependent field solved" "a match" "Clash"

(* The solution [y := z] meets a payload that binds [z]: the binder is
   renamed, and [z] stays free.  A solution that mentions a field, which its
   witness would capture, is rejected, and so is a residual that mentions a
   solved field, which would stay free. *)
let () =
  let br = {
    (branch ["y"] [PVar "y"]) with
    br_telescope =
      [Field ("y", nat_guard "y");
       Payload
         (mk_exists "z" type_any (mk_long_app (c "R") [Var "z"; Var "y"]))] } in
  (match alternative ~subject:None br ["y", PVar "z"] [] with
   | { alt_links =
         [Conjunct guard;
          Conjunct (Quant ("?", (z', _, App (App (Const "R", Var z''), r))))];
       _ } ->
      check_term "capture: guard at the solution" (nat_guard "z") guard;
      check_bool "capture: binder renamed" true (z' <> "z" && z' = z'');
      check_term "capture: solution free" (Var "z") r
   | alt -> report "capture" "a guard and a renamed binder"
              (show_alternative alt));
  let fields = branch ["n"; "x"] [PVar "n"] in
  check_rejected "solution mentioning a field" (fun () ->
    alternative ~subject:None fields ["n", PVar "x"] []);
  check_rejected "spine with no subject" (fun () ->
    alternative ~subject:None { fields with br_spine = Some (c "d") } [] []);
  check_rejected "residual mentioning a solved field" (fun () ->
    alternative ~subject:None fields ["n", PVar "i"] [PVar "j", PVar "n"])

(* The rule disjoins its alternatives under the antecedent, in order; with
   none it negates the atom under the antecedent. *)
let () =
  let outer f = mk_forall "i" type_any (mk_impl (c "K") f) in
  let atom = App (c "I", Var "i") in
  let a1 = { alt_links = [Witness "n"; Conjunct (nat_guard "n")];
             alt_equations = [mk_eq (Var "i") (Var "n")] } in
  let a2 = { alt_links = []; alt_equations = [mk_eq (Var "i") (c "O")] } in
  check_term "rule"
    (outer (mk_impl atom
              (mk_or (formula_of_alternative a1) (formula_of_alternative a2))))
    (rule ~outer ~atom ~hoist:true [a1; a2]);
  check_term "rule with no survivor" (outer (mk_not atom))
    (rule ~outer ~atom ~hoist:true [])

(* A conjunct of every alternative moves before their disjunction only if it
   mentions no witness; with one alternative, or without [hoist], nothing
   moves. *)
let () =
  let atom = App (c "I", Var "i") in
  let shared_witness = nat_guard "n" in
  let a1 = { alt_links =
               [Conjunct (nat_guard "i"); Witness "n"; Conjunct shared_witness];
             alt_equations = [mk_eq (Var "j") (Var "n")] } in
  let a2 = { alt_links = [Witness "n"; Conjunct shared_witness];
             alt_equations = [nat_guard "i"] } in
  check_names "shared conjuncts" [string_of_coqterm (nat_guard "i")]
    (List.map string_of_coqterm (shared_conjuncts [a1; a2]));
  check_term "hoisted"
    (mk_impl atom
       (mk_and (nat_guard "i")
          (mk_or
             (formula_of_alternative
                { a1 with alt_links = List.tl a1.alt_links })
             (formula_of_alternative { a2 with alt_equations = [] }))))
    (rule ~outer:Fun.id ~atom ~hoist:true [a1; a2]);
  check_term "not hoisted"
    (mk_impl atom
       (mk_or (formula_of_alternative a1) (formula_of_alternative a2)))
    (rule ~outer:Fun.id ~atom ~hoist:false [a1; a2]);
  check_names "one alternative shares nothing" []
    (List.map string_of_coqterm (shared_conjuncts [a1]))

(* A shared conjunct that occurs twice in one alternative is removed from
   it at every occurrence. *)
let () =
  let atom = App (c "I", Var "i") in
  let g = nat_guard "i" in
  let a1 = { alt_links = [Conjunct g; Witness "n"; Conjunct g];
             alt_equations = [mk_eq (Var "j") (Var "n")] } in
  let a2 = { alt_links = []; alt_equations = [g] } in
  check_term "hoisted at every occurrence"
    (mk_impl atom
       (mk_and g
          (mk_or
             (formula_of_alternative
                { a1 with alt_links = [Witness "n"] })
             (formula_of_alternative { a2 with alt_equations = [] }))))
    (rule ~outer:Fun.id ~atom ~hoist:true [a1; a2])

(* A conjunct of every alternative that mentions a witness of one of them
   only, the last, is not hoisted. *)
let () =
  let atom = App (c "I", Var "i") in
  let g = nat_guard "n" in
  let a1 = { alt_links = [Conjunct g];
             alt_equations = [mk_eq (Var "j") (Var "n")] } in
  let a2 = { alt_links = [Witness "n"; Conjunct g]; alt_equations = [] } in
  check_names "witness of one alternative" []
    (List.map string_of_coqterm (shared_conjuncts [a1; a2]));
  check_term "witness of one alternative: not hoisted"
    (mk_impl atom
       (mk_or (formula_of_alternative a1) (formula_of_alternative a2)))
    (rule ~outer:Fun.id ~atom ~hoist:true [a1; a2])

(* The fields whose type is a function of a solved field. *)
let () =
  let br = { (branch ["n"; "m"; "b"; "d"] []) with
             br_computed = ["b", ["n"]; "d", ["m"; "n"]] } in
  check_names "weaker guards" ["b"; "d"] (weaker_guards br ["n", PVar "i"]);
  check_names "weaker guards of another field" ["d"]
    (weaker_guards br ["m", PVar "i"]);
  check_names "no weaker guard" [] (weaker_guards br [])

(******************************************************************************)
(* The size and the clause estimate *)

let show_estimate = function
  | Some (clauses, literals) -> Printf.sprintf "(%d, %d)" clauses literals
  | None -> "None"

let check_estimate label polarity expected fm =
  let actual = clause_estimate polarity fm in
  if actual <> expected then
    report label (show_estimate expected) (show_estimate actual)

let check_int label expected actual =
  if expected <> actual then
    report label (string_of_int expected) (string_of_int actual)

let atom name = App (c name, Var "x")
let a = atom "a" and b = atom "b" and c3 = atom "c" and d = atom "d"
and e = atom "e"

(* Literals: an atom, an equation, a variable, [$True], [$False] and their
   negations, in both polarities. *)
let () =
  List.iter
    (fun (label, fm) ->
       check_estimate label Positive (Some (1, 1)) fm;
       check_estimate (label ^ ", denied") Negative (Some (1, 1)) fm;
       check_estimate ("negated " ^ label) Positive (Some (1, 1)) (mk_not fm))
    ["atom", a; "equation", mk_eq (Var "x") (Var "y"); "variable", Var "p";
     "constant", c "p"; "application of a variable", App (Var "f", c "x");
     "true", c "$True"; "false", c "$False"];
  check_estimate "true in a disjunction" Positive (Some (2, 4))
    (mk_or (mk_and a b) (c "$True"))

(* Conjunction adds, disjunction multiplies, with the literals of each side
   counted once per clause of the other. *)
let () =
  check_estimate "conjunction" Positive (Some (2, 2)) (mk_and a b);
  check_estimate "disjunction" Positive (Some (1, 2)) (mk_or a b);
  check_estimate "two conjunctions disjoined" Positive (Some (4, 8))
    (mk_or (mk_and a b) (mk_and c3 d));
  (* (3, 3) | (2, 2) is (6, 2 * 3 + 3 * 2), not (6, 3 * 3 + 2 * 2) *)
  check_estimate "unequal sides disjoined" Positive (Some (6, 12))
    (mk_or (mk_and a (mk_and b c3)) (mk_and d e));
  (* (3, 3) | (1, 2) is (3, 1 * 3 + 3 * 2) *)
  check_estimate "a conjunction and a disjunction" Positive (Some (3, 9))
    (mk_or (mk_and a (mk_and b c3)) (mk_or d e));
  check_estimate "denied conjunction" Negative (Some (1, 2)) (mk_and a b);
  check_estimate "denied disjunction" Negative (Some (2, 2)) (mk_or a b)

(* An implication asserted is the disjunction of its antecedent denied and
   its consequent; denied, the conjunction of its antecedent and its
   consequent denied. *)
let () =
  let fm = mk_impl (mk_and a b) (mk_or c3 d) in
  (* ~a | ~b | c | d *)
  check_estimate "implication" Positive (Some (1, 4)) fm;
  (* a & b & ~c & ~d *)
  check_estimate "implication denied" Negative (Some (4, 4)) fm;
  (* (~a | c) & (~b | c) *)
  check_estimate "disjunctive antecedent" Positive (Some (2, 4))
    (mk_impl (mk_or a b) c3);
  check_estimate "negated implication" Positive (Some (4, 4)) (mk_not fm)

(* An equivalence asserted is its two implications; denied, one side or the
   other and not both. *)
let () =
  let fm = mk_equiv a (mk_and b c3) in
  (* (~a | b) & (~a | c) & (~b | ~c | a) *)
  check_estimate "equivalence" Positive (Some (3, 7)) fm;
  check_estimate "equivalence denied" Negative (Some (3, 7)) fm;
  check_estimate "negated equivalence" Positive (Some (3, 7)) (mk_not fm);
  let nested = mk_equiv a (mk_equiv b c3) in
  check_estimate "nested equivalence" Positive (Some (4, 12)) nested;
  check_estimate "nested equivalence denied" Negative (Some (4, 12)) nested;
  check_estimate "equivalence as an antecedent" Positive (Some (2, 6))
    (mk_impl (mk_equiv a b) c3);
  check_estimate "equivalence of equivalences denied" Negative
    (Some (8, 32)) (mk_equiv (mk_equiv a b) (mk_equiv c3 d))

(* Quantifiers are dropped, in both polarities. *)
let () =
  let body = mk_or (mk_and a b) (mk_and c3 d) in
  let fm =
    mk_forall "x" type_any (mk_exists "y" type_any (mk_not (mk_not body)))
  in
  check_estimate "quantified" Positive (clause_estimate Positive body) fm;
  check_estimate "quantified, denied" Negative
    (clause_estimate Negative body) fm

(* A disjunction of 64 two-way conjunctions has 2^64 clauses, which a
   machine integer wraps; the estimate is the cap, and so are its literals.
   A count at the cap stays there under further disjunction and
   conjunction. *)
let () =
  let conjunctions =
    List.init 64 (fun i ->
      mk_and (atom ("p" ^ string_of_int i)) (atom ("q" ^ string_of_int i)))
  in
  let wide = join_right mk_or conjunctions in
  let cap = clause_estimate_cap in
  check_estimate "saturation" Positive (Some (cap, cap)) wide;
  check_estimate "saturation under a disjunction" Positive (Some (cap, cap))
    (mk_or wide wide);
  check_estimate "saturation under a conjunction" Positive (Some (cap, cap))
    (mk_and wide wide);
  (* 2^59 clauses of 59 literals each: the clauses below the cap, the
     literals above it *)
  check_estimate "clauses below the cap" Positive (Some (1 lsl 59, cap))
    (join_right mk_or (List.filteri (fun i _ -> i < 59) conjunctions))

(* What is not a formula has no estimate, wherever it stands; a term that
   is no formula inside an atom is not looked at. *)
let () =
  let lam = Lam ("y", type_any, Var "y") in
  check_estimate "abstraction" Positive None lam;
  check_estimate "abstraction in a conjunction" Positive None
    (mk_and a (mk_or b lam));
  check_estimate "abstraction under a quantifier, denied" Negative None
    (mk_forall "x" type_any (mk_impl lam a));
  check_estimate "connective with one argument" Positive None
    (mk_and a (App (c "&", b)));
  check_estimate "connective alone" Positive None (c "|");
  check_estimate "negation with two arguments" Positive None
    (App (App (c "~", a), b));
  check_estimate "application of an abstraction" Positive None
    (App (lam, Var "x"));
  check_estimate "abstraction inside an atom" Positive (Some (1, 1))
    (App (c "p", lam))

(* The size counts every node: an atom [p(x)] is three, a connective three
   besides its formulas, a quantifier two besides its body. *)
let () =
  check_int "size of an atom" 3 (size a);
  check_int "size of a conjunction" 9 (size (mk_and a b));
  check_int "size of a negation" 5 (size (mk_not a));
  check_int "size of an equation" 3 (size (mk_eq (Var "x") (Var "y")));
  check_int "size of a quantifier" 5 (size (mk_forall "x" type_any a))

(* The words that [f ()] allocates. *)
let allocated f =
  let before = Gc.minor_words () in
  ignore (Sys.opaque_identity (f ()));
  Gc.minor_words () -. before

(* The estimate's walk is linear: on a chain twice as deep it allocates at
   most three times as many words, give or take a constant, for chains of
   each binary connective nested to the right and to the left, of negations
   and of quantifiers.  A walk that visits a side twice at each level
   allocates 2^d times as much at depth d, which a chain of depth 16 shows
   within a fraction of a second. *)
let () =
  let depth = 8 in
  let chain nest n =
    let rec go d = if d = 0 then a else nest (go (d - 1)) in
    go n
  in
  let nestings =
    List.concat_map
      (fun (name, mk) ->
         [(name ^ "s nested to the right", fun fm -> mk a fm);
          (name ^ "s nested to the left", fun fm -> mk fm a)])
      ["conjunction", mk_and; "disjunction", mk_or; "implication", mk_impl;
       "equivalence", mk_equiv]
    @ [("negations", mk_not); ("quantifiers", mk_forall "x" type_any)]
  in
  List.iter
    (fun (name, nest) ->
       let short = chain nest depth and long = chain nest (2 * depth) in
       let check_linear label polarity =
         let words fm = allocated (fun () -> clause_estimate polarity fm) in
         let bound = 3. *. words short +. 64. in
         let found = words long in
         if found > bound then
           report (label ^ " of " ^ name)
             (Printf.sprintf "at most %.0f words" bound)
             (Printf.sprintf "%.0f words" found)
       in
       check_linear "estimate" Positive;
       check_linear "denied estimate" Negative)
    nestings

(* A chain of 100000 conjuncts nested to the right is walked to its end. *)
let () =
  let n = 100000 in
  let chain = join_right mk_and (List.init n (fun _ -> a)) in
  check_estimate "long chain" Positive (Some (n, n)) chain;
  check_int "size of a long chain" (3 * n + 3 * (n - 1)) (size chain)

let () =
  if !failures > 0 then
    begin
      Printf.eprintf "%d index matcher check(s) failed\n" !failures;
      exit 1
    end
  else
    print_endline "index matcher checks passed"
