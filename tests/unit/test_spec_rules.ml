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

let check_int label expected actual =
  if expected <> actual then
    report label (string_of_int expected) (string_of_int actual)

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
  match_indices ~dependent_ctor ~ctor_inductive
    ~local_eqs:(prepare_local_equalities local_eqs) ~targets br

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
            ~local_eqs:no_local_equalities ~targets:[zero]
            (branch [] [nil (c "A")])))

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
  check_names "two clashes: used" ["e1"; "e2"] used.local_eqs;
  let (outcome, used) =
    run ~local_eqs:["e1", stuck "k1", zero; "e2", stuck "k2", succ (stuck "m")]
      [stuck "k1"; stuck "k2"]
      (branch ["n"; "p"] [succ (PVar "n"); succ (PVar "p")]) in
  check_outcome "a replacement after a clash" Clash outcome;
  check_names "a replacement after a clash: used" ["e1"; "e2"] used.local_eqs

(* The equalities that the trials of a fact consulted, a clashing one's
   included, sorted and each once. *)
let () =
  let used local_eqs = { local_eqs; dependent_injectivity = false } in
  let clashing =
    snd (run ~local_eqs:["e1", stuck "k", zero] [stuck "k"]
           (branch ["n"] [succ (PVar "n")])) in
  check_names "consulted equalities"
    ["e"; "e'"; "e0"; "e1"; "e10"; "e2"]
    (consulted_equalities
       [used ["e2"; "e10"]; clashing; used []; used ["e0"; "e'"; "e2"];
        used ["e"; "e1"]]);
  check_names "consulted equalities: none" [] (consulted_equalities [])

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
  let br_s = branch ["n"] [succ (PVar "n")] in
  check_rejected "field in the left side of a local equality"
    (fun () -> run ~local_eqs:["e", succ (PVar "n"), stuck "a"] [stuck "a"]
                 br_s);
  check_rejected "field in the right side of a local equality"
    (fun () -> run ~local_eqs:["e", stuck "k", succ (PVar "n")] [stuck "k"]
                 br_s);
  check_rejected "field in an equality that identifies parameters"
    (fun () ->
       run ~local_eqs:["e", stuck "A", PStuck (App (c "g", Var "x"))]
         [cons (c "A") (stuck "a") (stuck "l")]
         (branch ["x"; "l0"]
            [cons (App (c "g", Var "x")) (PVar "x") (PVar "l0")]));
  (* an equality is read where it is consulted: one with a field that no
     comparison consults is accepted *)
  let (outcome, used) =
    run ~local_eqs:["e", n_in, zero; "e2", stuck "k", succ (PVar "n")]
      [stuck "a"] br_s in
  check_outcome "field in an equality not consulted"
    (Match ([], [stuck "a", succ (PVar "n")])) outcome;
  check_names "field in an equality not consulted: used" [] used.local_eqs

(******************************************************************************)
(* Prepared local equalities *)

(* A stuck term is replaced by the constructor of the first equality
   between it and a constructor, whichever the side, and is unfolded at
   that constructor. *)
let () =
  let br = branch ["n"] [succ (PVar "n")] in
  let prepared = prepare_local_equalities in
  check_int "unfolded size: no equality" 1
    (unfolded_size no_local_equalities (stuck "k"));
  check_int "unfolded size: as written without equalities" 5
    (unfolded_size no_local_equalities
       (succ (cons (c "A") zero (stuck "k"))));
  check_int "unfolded size: a replacement" 2
    (unfolded_size (prepared ["e", stuck "k", succ (stuck "m")]) (stuck "k"));
  check_int "unfolded size: a replacement in the other orientation" 2
    (unfolded_size (prepared ["e", succ (stuck "m"), stuck "k"]) (stuck "k"));
  check_int "unfolded size: the constructor side is not replaced" 2
    (unfolded_size (prepared ["e", stuck "k", succ (stuck "m")])
       (succ (stuck "m")));
  check_int "unfolded size: under a constructor" 4
    (unfolded_size (prepared ["e", stuck "k", succ (succ (stuck "m"))])
       (succ (stuck "k")));
  check_int "unfolded size: no constructor side" 1
    (unfolded_size (prepared ["e", stuck "k", stuck "m"]) (stuck "k"));
  List.iter
    begin fun (label, local_eqs) ->
      check_int ("first equality wins: " ^ label ^ ": unfolded size") 1
        (unfolded_size (prepared local_eqs) (stuck "k"));
      let (outcome, used) = run ~local_eqs [stuck "k"] br in
      check_outcome ("first equality wins: " ^ label) Clash outcome;
      check_names ("first equality wins: " ^ label ^ ": used") ["e1"]
        used.local_eqs
    end
    ["same orientation", ["e1", stuck "k", zero; "e2", stuck "k",
                          succ (stuck "m")];
     "other orientation", ["e1", zero, stuck "k"; "e2", stuck "k",
                           succ (stuck "m")];
     "second other", ["e1", stuck "k", zero; "e2", succ (stuck "m"),
                      stuck "k"]]

(* A replacement that leads back to the term it replaces is dropped; a term
   that reaches such a cycle without being on it keeps its own. *)
let () =
  let prepared = prepare_local_equalities in
  let br = branch ["n"] [succ (PVar "n")] in
  let cycle = ["e", stuck "k", succ (stuck "k")] in
  check_int "cycle dropped: unfolded size" 1
    (unfolded_size (prepared cycle) (stuck "k"));
  let (outcome, used) = run ~local_eqs:cycle [stuck "k"] br in
  check_outcome "cycle dropped"
    (Match ([], [stuck "k", succ (PVar "n")])) outcome;
  check_names "cycle dropped: used" [] used.local_eqs;
  let long_cycle =
    ["e1", stuck "k", succ (stuck "j"); "e2", stuck "j", succ (stuck "k")] in
  check_int "long cycle dropped: unfolded size" 1
    (unfolded_size (prepared long_cycle) (stuck "j"));
  let into_cycle =
    ["e1", stuck "k", succ (stuck "a"); "e2", stuck "a", succ (stuck "a")] in
  check_int "a term that reaches a cycle keeps its replacement" 2
    (unfolded_size (prepared into_cycle) (stuck "k"));
  let (outcome, used) = run ~local_eqs:into_cycle [stuck "k"] br in
  check_outcome "a term that reaches a cycle: match"
    (Match (["n", stuck "a"], [])) outcome;
  check_names "a term that reaches a cycle: used" ["e1"] used.local_eqs

(* The equality of two parameters is the first whose sides they are, in
   either orientation. *)
let () =
  let targets = [cons (c "A") (stuck "a") (stuck "l")] in
  let br = branch ["x"; "l0"] [cons (c "B") (PVar "x") (PVar "l0")] in
  List.iter
    begin fun (label, local_eqs) ->
      let (outcome, used) = run ~local_eqs targets br in
      check_outcome ("identification: " ^ label)
        (Match (["x", stuck "a"; "l0", stuck "l"], [])) outcome;
      check_names ("identification: " ^ label ^ ": used") ["e1"]
        used.local_eqs
    end
    ["first of two", ["e1", stuck "A", stuck "B"; "e2", stuck "A",
                      stuck "B"];
     "first, the other orientation", ["e1", stuck "B", stuck "A";
                                      "e2", stuck "A", stuck "B"];
     "after an unrelated one", ["e0", stuck "A", stuck "C";
                                "e1", stuck "B", stuck "A"]]

(* The unfolded size counts a shared unfolding at each of its uses: with
   [k_i = (k_(i+1), k_(i+1))] at the parameters [T] and [T] it is
   [2 ^ (n + 2) - 3] for [k_1] at depth [n], each stuck term unfolded
   once, and it saturates at the cap where it would exceed it. *)
let () =
  let prod = pair (c "T") (c "T") in
  let k i = stuck ("k" ^ string_of_int i) in
  let chain depth =
    prepare_local_equalities
      (List.init depth
         (fun i ->
            ("e" ^ string_of_int i, k (i + 1),
             prod (k (i + 2)) (k (i + 2)))))
  in
  check_int "shared unfolding at depth 1" 5 (unfolded_size (chain 1) (k 1));
  check_int "shared unfolding at depth 2" 13 (unfolded_size (chain 2) (k 1));
  check_int "shared unfolding at depth 10" (4096 - 3)
    (unfolded_size (chain 10) (k 1));
  check_int "shared unfolding saturates" clause_estimate_cap
    (unfolded_size (chain 100) (k 1));
  check_int "shared unfolding saturates under a constructor"
    clause_estimate_cap (unfolded_size (chain 100) (succ (k 1)));
  (* the unfolded pattern of the same chain: each use of k2 unfolded, built
     once and shared, of the size that [unfolded_size] counts *)
  let k3 = prod (k 4) (k 4) in
  let k2 = prod k3 k3 in
  check_pat "shared unfolded pattern at depth 2" (prod k2 k2)
    (unfolded_pattern (chain 3) (k 1));
  (match unfolded_pattern (chain 3) (k 1) with
   | PCtor (_, _, [l; r]) ->
      check_bool "shared unfolded pattern: one unfolding of k2" true (l == r)
   | _ -> report "shared unfolded pattern" "a pair" "another shape");
  List.iter
    (fun depth ->
       check_int
         ("unfolded pattern of the unfolded size at depth "
          ^ string_of_int depth)
         (unfolded_size (chain depth) (succ (k 1)))
         (unfolded_size no_local_equalities
            (unfolded_pattern (chain depth) (succ (k 1)))))
    [0; 1; 2; 10]

(* The unfolded pattern replaces a stuck term that is a pattern itself, in
   a field of a constructor too, recursively, and leaves a stuck term
   without a replacement, and one inside a translated term, as written;
   without equalities it is the pattern as written. *)
let () =
  let eqs =
    prepare_local_equalities
      ["e1", stuck "k", succ (succ (stuck "m"));
       "e2", stuck "m", cons (c "k") (stuck "a") (nil (c "k"))]
  in
  let p =
    pair (c "k") (App (c "f", c "k")) (succ (stuck "k"))
      (PStuck (App (c "g", c "m")))
  in
  check_pat "unfolded pattern in a field, recursively"
    (pair (c "k") (App (c "f", c "k"))
       (succ (succ (succ (cons (c "k") (stuck "a") (nil (c "k"))))))
       (PStuck (App (c "g", c "m"))))
    (unfolded_pattern eqs p);
  check_int "unfolded pattern in a field: its size" (unfolded_size eqs p)
    (unfolded_size no_local_equalities (unfolded_pattern eqs p));
  check_pat "unfolded pattern without equalities" p
    (unfolded_pattern no_local_equalities p)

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
        [mk_eq (Var "X") (mk_long_app (c "pack") [Var "i"; Var "x"; Var "y"])];
      alt_recursive = [] }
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
        [mk_eq (Var "j") (term_of_pat add); mk_eq (Var "i") (term_of_pat mul)];
      alt_recursive = [] }
    (alternative ~subject:None stepv [] [PVar "i", mul; PVar "j", add]);
  check_term "no equation" (mk_and (c "$True") (c "$True"))
    (formula_of_alternative
       (alternative ~subject:None (branch ["n"] [PVar "n"]) ["n", PVar "i"]
          []));
  check_term "nothing at all" (c "$True")
    (formula_of_alternative
       { alt_links = []; alt_equations = []; alt_recursive = [] })

(* A repeated index: one solution, and the equation of the two formals. *)
let () =
  let rep = branch ["n"] [PVar "n"; PVar "n"] in
  match run [PVar "i"; PVar "j"] rep with
  | (Match (solved, residual), _) ->
     check_alternative "repeated index"
       { alt_links = [Conjunct (c "$True")];
         alt_equations = [mk_eq (Var "j") (Var "i")];
         alt_recursive = [] }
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
      alt_equations = []; alt_recursive = [] }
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

(* The consequent of a rule at a pattern whose antecedent states
   [premises], none by default, and whether it states nothing. *)
let at_pattern ?(premises = []) alternatives =
  pattern_consequent ~premises alternatives

let states_nothing ?premises alternatives =
  at_pattern ?premises alternatives = Nothing

(* The rule disjoins its alternatives under the antecedent, in order; with
   none it negates the atom under the antecedent. *)
let () =
  let outer f = mk_forall "i" type_any (mk_impl (c "K") f) in
  let atom = App (c "I", Var "i") in
  let a1 = { alt_links = [Witness "n"; Conjunct (nat_guard "n")];
             alt_equations = [mk_eq (Var "i") (Var "n")];
             alt_recursive = [] } in
  let a2 = { alt_links = []; alt_equations = [mk_eq (Var "i") (c "O")];
             alt_recursive = [] } in
  check_term "rule"
    (outer (mk_impl atom
              (mk_or (formula_of_alternative a1) (formula_of_alternative a2))))
    (rule ~outer ~atom (at_pattern [a1; a2]));
  check_term "rule with no survivor" (outer (mk_not atom))
    (rule ~outer ~atom (at_pattern []))

(* A conjunct of every alternative moves before their disjunction only if it
   mentions no witness; with one alternative, or in the form of the generic
   inverse, nothing moves.  At a pattern an alternative states no [$True]
   after its links. *)
let () =
  let atom = App (c "I", Var "i") in
  let shared_witness = nat_guard "n" in
  let a1 = { alt_links =
               [Conjunct (nat_guard "i"); Witness "n"; Conjunct shared_witness];
             alt_equations = [mk_eq (Var "j") (Var "n")];
             alt_recursive = [] } in
  let a2 = { alt_links = [Witness "n"; Conjunct shared_witness];
             alt_equations = [nat_guard "i"]; alt_recursive = [] } in
  check_names "shared conjuncts" [string_of_coqterm (nat_guard "i")]
    (List.map string_of_coqterm (shared_conjuncts [a1; a2]));
  check_term "hoisted"
    (mk_impl atom
       (mk_and (nat_guard "i")
          (mk_or
             (formula_of_alternative
                { a1 with alt_links = List.tl a1.alt_links })
             (mk_exists "n" type_any shared_witness))))
    (rule ~outer:Fun.id ~atom (at_pattern [a1; a2]));
  check_term "not hoisted"
    (mk_impl atom
       (mk_or (formula_of_alternative a1) (formula_of_alternative a2)))
    (rule ~outer:Fun.id ~atom (inverse_consequent [a1; a2]));
  check_names "one alternative shares nothing" []
    (List.map string_of_coqterm (shared_conjuncts [a1]))

(* A shared conjunct that occurs twice in one alternative is removed from
   it at every occurrence.  The second alternative then states nothing, so
   their disjunction holds and the rule states the shared conjunct alone. *)
let () =
  let atom = App (c "I", Var "i") in
  let g = nat_guard "i" in
  let a1 = { alt_links = [Conjunct g; Witness "n"; Conjunct g];
             alt_equations = [mk_eq (Var "j") (Var "n")];
             alt_recursive = [] } in
  let a2 = { alt_links = []; alt_equations = [g]; alt_recursive = [] } in
  check_term "hoisted at every occurrence" (mk_impl atom g)
    (rule ~outer:Fun.id ~atom (at_pattern [a1; a2]));
  check_bool "hoisted at every occurrence: states something" false
    (states_nothing [a1; a2])

(* A conjunct of every alternative that mentions a witness of one of them
   only, the last, is not hoisted. *)
let () =
  let atom = App (c "I", Var "i") in
  let g = nat_guard "n" in
  let a1 = { alt_links = [Conjunct g];
             alt_equations = [mk_eq (Var "j") (Var "n")];
             alt_recursive = [] } in
  let a2 = { alt_links = [Witness "n"; Conjunct g]; alt_equations = [];
             alt_recursive = [] } in
  check_names "witness of one alternative" []
    (List.map string_of_coqterm (shared_conjuncts [a1; a2]));
  check_term "witness of one alternative: not hoisted"
    (mk_impl atom
       (mk_or (formula_of_alternative a1) (mk_exists "n" type_any g)))
    (rule ~outer:Fun.id ~atom (at_pattern [a1; a2]))

(* At a pattern, a conjunct that the antecedent states is not stated again,
   in a link or an equation: [ev(S(S(k)))] with the guard [Nat(k)] in the
   antecedent states [ev(k)] alone, and without the guard [Nat(k) &
   ev(k)].  A witness with nothing left after it states nothing, and so
   does an alternative with nothing left: the rule at [ev(O)] is [ev(O) =>
   $True], which states nothing, and so does one whose only conjunct the
   antecedent states.  The negated atom states something. *)
let () =
  let ev t = App (c "ev", t) in
  let k = Var "k" in
  let atom = ev (App (c "S", App (c "S", k))) in
  let a = { alt_links = [Conjunct (nat_guard "k"); Conjunct (ev k)];
            alt_equations = []; alt_recursive = [] } in
  let outer body = mk_forall "k" type_any (mk_impl (nat_guard "k") body) in
  check_term "premise not stated again"
    (outer (mk_impl atom (ev k)))
    (rule ~outer ~atom (at_pattern ~premises:[nat_guard "k"] [a]));
  check_term "no premise"
    (mk_impl atom (mk_and (nat_guard "k") (ev k)))
    (rule ~outer:Fun.id ~atom (at_pattern [a]));
  check_term "generic inverse keeps the premise and $True"
    (mk_impl atom (mk_and (nat_guard "k") (mk_and (ev k) (c "$True"))))
    (rule ~outer:Fun.id ~atom (inverse_consequent [a]));
  let empty = { alt_links = []; alt_equations = []; alt_recursive = [] } in
  let at_zero = ev (c "O") in
  check_term "states nothing" (mk_impl at_zero (c "$True"))
    (rule ~outer:Fun.id ~atom:at_zero (at_pattern [empty]));
  check_bool "states nothing: at O" true (states_nothing [empty]);
  let guard_only = { a with alt_links = [Conjunct (nat_guard "k")] } in
  check_bool "states nothing: only a premise" true
    (states_nothing ~premises:[nat_guard "k"] [guard_only]);
  check_bool "states something: the guard without the premise" false
    (states_nothing [guard_only]);
  let witness_only = { empty with alt_links = [Witness "n"] } in
  check_bool "states nothing: a witness alone" true
    (states_nothing [witness_only; a]);
  check_term "a witness alone: the disjunction left out"
    (mk_impl atom (c "$True"))
    (rule ~outer:Fun.id ~atom (at_pattern [witness_only; a]));
  check_bool "states something: no alternative" false
    (states_nothing [])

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
    (Some (8, 32)) (mk_equiv (mk_equiv a b) (mk_equiv c3 d));
  (* sides whose estimates differ in the two polarities, p & q and
     r | s | t: denied, (p | r | s | t) & (q | r | s | t) &
     (~p | ~q | ~r) & (~p | ~q | ~s) & (~p | ~q | ~t); asserted,
     (~p | ~q | r | s | t) & (~r | p) & (~r | q) & ... & (~t | q) *)
  let uneven = mk_equiv (mk_and a b) (mk_or c3 (mk_or d e)) in
  check_estimate "equivalence of uneven sides denied" Negative
    (Some (5, 17)) uneven;
  check_estimate "equivalence of uneven sides" Positive (Some (7, 17)) uneven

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

(* An equality applied as a term, [=] at a type and two terms, is an atom:
   a literal in both polarities and under a connective.  At fewer or more
   arguments it is no formula. *)
let () =
  let applied = App (App (App (c "=", c "nat"), Var "x"), c "O") in
  check_estimate "applied equality" Positive (Some (1, 1)) applied;
  check_estimate "applied equality, denied" Negative (Some (1, 1)) applied;
  check_estimate "applied equality in a disjunction" Positive (Some (2, 4))
    (mk_or (mk_and a applied) b);
  check_estimate "equality at two arguments" Positive None
    (App (App (c "=", c "nat"), Var "x"));
  check_estimate "equality at four arguments" Positive None
    (App (applied, Var "y"));
  check_estimate "equality alone" Positive None (c "=")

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

(******************************************************************************)
(* A template at targets *)

(* The informative formals are replaced by the variables given, the proof
   formal follows them with its premise at the targets, and the atom and
   the branch are at the targets. *)
let () =
  let tm =
    { (formal_template formal_branch) with
      tm_formals =
        [Informative ("i", None);
         Proof ("h", mk_long_app (c "Q") [Var "i"; Var "j"]);
         Informative ("j", None)] }
  in
  let k = succ (PVar "k") in
  let targets = [PVar "z"; k] in
  let variables = [Informative ("z", None); Informative ("k", Some (c "G"))] in
  let at = template_at_targets tm ~params:[] ~variables ~targets in
  check_bool "template at targets: formals" true
    (at.tm_formals
     = variables
       @ [Proof ("h", mk_long_app (c "Q") [Var "z"; term_of_pat k])]);
  check_term "template at targets: atom"
    (has_type "X" (mk_long_app (c "fam") [Var "z"; term_of_pat k]))
    at.tm_atom;
  let br = branch_at_targets tm ~targets formal_branch in
  check_bool "template at targets: branch" true
    (List.map (fun br -> (br.br_indices, br.br_spine)) at.tm_branches
     = [(br.br_indices, br.br_spine)]);
  check_rejected "template at targets: too few targets" (fun () ->
    template_at_targets tm ~params:[] ~variables ~targets:[PVar "z"])

(* A template of [Lst (A : Type) : list A -> Prop] with the constructors
   [lnil : Lst A nil] and [lcons : forall a l, Lst A l -> Lst A (cons a (cons
   a l))]: the parameter [A] stands in the parameters of the constructors of
   the index patterns, in the guards of the fields and in the payload. *)
let lst_template = {
  tm_params = [Informative ("A", Some (has_type "A" (c "Type")))];
  tm_formals = [Informative ("l", None)];
  tm_subject = None;
  tm_atom = mk_long_app (c "Lst") [Var "A"; Var "l"];
  tm_branches =
    [{ (branch [] [nil (Var "A")]) with br_ctor = "lnil" };
     { br_ctor = "lcons";
       br_telescope =
         [Field ("a", has_type "a" (Var "A"));
          Field ("t", has_type "t" (App (c "list", Var "A")));
          Payload (mk_long_app (c "Lst") [Var "A"; Var "t"])];
       br_indices =
         [cons (Var "A") (PVar "a") (cons (Var "A") (PVar "a") (PVar "t"))];
       br_spine = None;
       br_recursive =
         [{ re_family = "Lst"; re_subject = None; re_same_params = true;
            re_indices = Some [PVar "t"] }];
       br_computed = [] }] }

(* The rule of a template put at a node, under the antecedent of the
   generic inverse without Hammer ClosureGuards: the parameters and the
   variables bound, over the guards that they have. *)
let node_rule at survivors =
  let variables = at.tm_params @ at.tm_formals in
  rule
    ~outer:(fun body ->
      mk_long_forall
        (List.filter_map
           (function Informative (x, _) -> Some (x, type_any) | Proof _ -> None)
           variables)
        (List.fold_right mk_impl
           (List.filter_map
              (function Informative (_, g) -> g | Proof (_, p) -> Some p)
              variables)
           body))
    ~atom:at.tm_atom
    (at_pattern
       (List.map
          (fun (br, solved, residual) ->
             alternative ~subject:at.tm_subject br solved residual)
          survivors))

(* The survivors of the branches of [at] at its targets. *)
let survivors at targets =
  List.filter_map
    (fun br ->
       match run targets br with
       | (Match (solved, residual), _) -> Some (br, solved, residual)
       | (Clash, _) -> None)
    at.tm_branches

let closed label t =
  check_names (label ^ ": closed") [] (get_free_varnames t)

(* At a node whose parameter is [B], not the template's [A]: [nil B] meets
   [lnil] with no residual and clashes with [lcons]; [cons B x (cons B y
   u)] meets [lcons] with [a := x] and [t := u] and the residual [y = x];
   the guards of the fields and the parameters of the patterns are at [B],
   and both rules are closed.  A template refreshed first, whose parameter
   then has a name of its own, is put at [B] as well. *)
let () =
  let params = ["B"] in
  let at_nil =
    template_at_targets lst_template ~params ~variables:[]
      ~targets:[nil (Var "B")]
  in
  check_bool "template at a node: parameter renamed" true
    (at_nil.tm_params = [Informative ("B", Some (has_type "B" (c "Type")))]);
  check_term "template at a node: atom"
    (mk_long_app (c "Lst") [Var "B"; term_of_pat (nil (Var "B"))])
    at_nil.tm_atom;
  (match survivors at_nil [nil (Var "B")] with
   | [(br, [], [])] -> check_names "nil: survivor" ["lnil"] [br.br_ctor]
   | s -> report "nil: survivors" "lnil with no residual"
            (string_of_int (List.length s) ^ " survivors"));
  closed "nil" (node_rule at_nil (survivors at_nil [nil (Var "B")]));
  let target =
    cons (Var "B") (PVar "x") (cons (Var "B") (PVar "y") (PVar "u"))
  in
  let variables =
    [Informative ("x", Some (has_type "x" (Var "B")));
     Informative ("y", Some (has_type "y" (Var "B")));
     Informative ("u", Some (has_type "u" (App (c "list", Var "B"))))]
  in
  List.iter
    (fun (label, tm) ->
       let at = template_at_targets tm ~params ~variables ~targets:[target] in
       match survivors at [target] with
       | [(br, solved, residual)] ->
          check_names (label ^ ": survivor") ["lcons"] [br.br_ctor];
          (match br.br_telescope with
           | Field (a, g) :: _ ->
              check_term (label ^ ": guard at the parameter")
                (has_type a (Var "B")) g
           | _ -> report (label ^ ": field") "a field" "none");
          check_int (label ^ ": solved") 2 (List.length solved);
          check_names (label ^ ": residual") ["PVar y = PVar x"]
            (List.map
               (fun (t, p) -> string_of_pat t ^ " = " ^ string_of_pat p)
               residual);
          closed label (node_rule at [(br, solved, residual)])
       | s -> report (label ^ ": survivors") "lcons"
                (string_of_int (List.length s) ^ " survivors"))
    [("cons", lst_template); ("refreshed", refresh_template lst_template)]

(* The parameters given are counted, and a field named as a parameter or
   as a variable of the node is rejected. *)
let () =
  check_rejected "template at a node: no parameter" (fun () ->
    template_at_targets lst_template ~params:[] ~variables:[]
      ~targets:[nil (Var "B")]);
  check_rejected "template at a node: a field as a parameter" (fun () ->
    template_at_targets lst_template ~params:["a"] ~variables:[]
      ~targets:[nil (Var "a")]);
  check_rejected "template at a node: a field as a variable" (fun () ->
    template_at_targets lst_template ~params:["B"]
      ~variables:[Informative ("t", None)] ~targets:[PVar "t"])

(* A node with a proof variable, as a node below a split of the index of
   [PG : t -> Prop] has where the candidates state guards: [pg1 : forall
   n (p : G n), PG (P n O)] and [pg2 : forall u, PG (Q u)], at the targets
   [P x O] with the variables [x] and the proof [h] of [G x].  The
   proof stays among the formals, in its place, its premise is stated and
   is no conjunct of the consequent, which without the premise holds it,
   and the rule binds every variable it mentions.  Refreshing a cover
   renames the proof and the variables of its proposition with the other
   variables. *)
let () =
  let gt x = App (c "G", Var x) in
  let t_guard x = has_type x (c "t") in
  let tm = {
    tm_params = [];
    tm_formals = [Informative ("t", None)];
    tm_subject = None;
    tm_atom = App (c "PG", Var "t");
    tm_branches =
      [{ (branch ["n"] [ctor_p (PVar "n") zero]) with
         br_ctor = "pg1";
         br_telescope = [Field ("n", t_guard "n"); Payload (gt "n")] };
       { (branch ["u"] [ctor_q (PVar "u")]) with br_ctor = "pg2" }] }
  in
  let targets = [ctor_p (PVar "x") zero] in
  let variables =
    [Informative ("x", Some (t_guard "x")); Proof ("h", gt "x")]
  in
  let at = template_at_targets tm ~params:[] ~variables ~targets in
  check_bool "proof variable: formals" true (at.tm_formals = variables);
  let alternatives =
    List.map
      (fun (br, solved, residual) ->
         alternative ~subject:at.tm_subject br solved residual)
      (survivors at targets)
  in
  check_int "proof variable: survivors" 1 (List.length alternatives);
  let premises = [t_guard "x"; gt "x"] in
  let rec mentions t =
    t = gt "x" ||
      match t with
      | App (a, b) -> mentions a || mentions b
      | Quant (_, (_, _, body)) -> mentions body
      | _ -> false
  in
  let conjuncts consequent =
    match consequent with
    | Implication fm -> mentions fm
    | Negation | Nothing -> false
  in
  check_bool "proof variable: the premise is no conjunct" false
    (conjuncts (pattern_consequent ~premises alternatives));
  check_bool "proof variable: the conjunct without the premise" true
    (conjuncts (pattern_consequent ~premises:[] alternatives));
  closed "proof variable"
    (rule
       ~outer:(fun body ->
         mk_forall "x" type_any
           (List.fold_right mk_impl premises body))
       ~atom:at.tm_atom (pattern_consequent ~premises alternatives));
  let candidate =
    { cd_variables =
        [Informative ("var_0_x_3", Some (t_guard "var_0_x_3"));
         Proof ("var_1_h_4", gt "var_0_x_3")];
      cd_survivors = ["pg1"]; cd_eliminated = 1; cd_solved = 0;
      cd_fields = { sf_solved = 0; sf_weaker = 0 };
      cd_dependent = false; cd_recursive = []; cd_states_nothing = false;
      cd_side = false;
      cd_rule =
        mk_forall "var_0_x_3" type_any
          (mk_forall "var_1_h_4" type_any (gt "var_0_x_3")) }
  in
  let cover =
    { cv_leaves =
        [{ lf_ordinal = 1; lf_targets = [PVar "var_0_x_3"];
           lf_visited = true; lf_stop = No_demand;
           lf_visit =
             Some { vs_demands = []; vs_size = 1; vs_clauses = Some 1;
                    vs_candidate = candidate } }];
      cv_limits = { lm_depth = 2; lm_size = 1; lm_clauses = None;
                    lm_work = 1 };
      cv_size = 1; cv_clauses = 1; cv_work = 1 }
  in
  match (refresh_cover cover).cv_leaves with
  | [{ lf_targets = [PVar x];
       lf_visit =
         Some { vs_candidate =
                  { cd_variables = [Informative (x', _); Proof (h, p)];
                    cd_rule; _ }; _ }; _ }] ->
     check_bool "proof variable: refreshed" true
       (x = x' && x <> "var_0_x_3" && h <> "var_1_h_4"
        && String.starts_with ~prefix:"var_1_h_" h && p = gt x
        && cd_rule = mk_forall x type_any (mk_forall h type_any (gt x)))
  | _ -> report "proof variable: refreshed" "one leaf" "another shape"

(******************************************************************************)
(* The cover walk *)

(* The work of a visit: the atom [$HasType(X, fam i j)], nine nodes, and
   for the one branch the targets, [z] and [S(k)], three nodes, and its
   pieces: the guards, nine and eleven nodes, the payload, nine, the index
   patterns, seven and one, and the spine, nine. *)
let () =
  check_int "visit work" (9 + 3 + 9 + 11 + 9 + 7 + 1 + 9)
    (visit_work (formal_template formal_branch) ~local_eqs:no_local_equalities
       ~targets:[PVar "z"; succ (PVar "k")])

(* The targets are counted at their unfolding by the local equalities, in
   each branch: with [k = S(S(m))] the target [S(k)] counts four nodes,
   [S(S(S(m)))], two more than as written.  [z = f(a, b)], whose sides are
   no constructor, and [j = S(m)], which no target reaches, add nothing;
   a target unfolded past the cap saturates it. *)
let () =
  let local_eqs =
    prepare_local_equalities
      ["e", stuck "k", succ (succ (stuck "m"));
       "e2", PVar "z", PStuck (mk_long_app (Const "f") [Const "a"; Const "b"]);
       "e3", stuck "j", succ (stuck "m")]
  in
  let targets = [PVar "z"; succ (stuck "k")] in
  let tm = formal_template formal_branch in
  let two = { tm with tm_branches = [formal_branch; formal_branch] } in
  check_int "visit work with local equalities"
    (9 + 5 + 9 + 11 + 9 + 7 + 1 + 9)
    (visit_work tm ~local_eqs ~targets);
  check_int "visit work with local equalities, two branches"
    (visit_work two ~local_eqs:no_local_equalities ~targets + 2 * 2)
    (visit_work two ~local_eqs ~targets);
  let unfolding =
    prepare_local_equalities
      (List.init 100
         (fun i ->
            let k j = stuck ("k" ^ string_of_int j) in
            ("e" ^ string_of_int i, k i, cons (c "A") (k (i + 1)) (k (i + 1)))))
  in
  check_int "visit work saturates" clause_estimate_cap
    (visit_work two ~local_eqs:unfolding ~targets:[PVar "z"; stuck "k0"])

let () =
  check_int "saturating product with zero" 0 (saturating_mul 5 0);
  check_int "saturating product" clause_estimate_cap
    (saturating_mul clause_estimate_cap 2);
  check_int "saturating sum" clause_estimate_cap
    (saturating_add clause_estimate_cap 1);
  (* the cap is odd: twice its half is one below it, and not over it *)
  check_int "saturating product one below the cap" (clause_estimate_cap - 1)
    (saturating_mul (clause_estimate_cap / 2) 2);
  check_names "pattern variables in pre-order, each once" ["a"; "b"; "c"]
    (pat_variables
       [PCtor ("P", [Var "x"], [PVar "a"; succ (PVar "b")]); PVar "a";
        PStuck (Var "d"); PVar "c"])

(* A mock family over tuples of naturals: a node is its tuple of targets, a
   variable splits into [O] and [S] of a variable named after it with a
   prime, and the visit is [visit] of the targets, the candidate the
   targets printed.  [splittable] says which variables may be split,
   [represented] which children are represented, [work] is the work of a
   node and [child_work] that of building a child.  The visits are
   counted, and so are, in [splits] and [builds], the calls of [co_split]
   and of the builders. *)
let rec show_target p =
  match p with
  | PVar x -> x
  | PCtor ("O", [], []) -> "O"
  | PCtor ("S", [], [q]) -> "S" ^ show_target q
  | _ -> string_of_pat p

let show_targets ps = String.concat "," (List.map show_target ps)

let mock_visit ?(size = 1) ?(clauses = Some 1) demands targets =
  { vs_demands = demands; vs_size = size; vs_clauses = clauses;
    vs_candidate = show_targets targets }

let mock_walk ?(depth = 2) ?(size = 1000) ?(clauses = Some 1000)
      ?(work_limit = 1000) ?(splittable = fun _ -> true)
      ?(represented = fun _ -> true) ?(work = fun _ -> 1) ?(child_work = 0)
      ?(charged = fun _ _ -> true) ?(splits = ref 0) ?(builds = ref 0)
      ~visit root =
  let visits = ref 0 in
  let child n k p =
    { ch_work = child_work;
      ch_build =
        (fun () ->
           incr builds;
           let child = List.map (subst_pat k p) n in
           if represented child then Some child else None) }
  in
  let oracle = {
    co_targets = Fun.id;
    co_work = work;
    co_visit = (fun n -> incr visits; visit n);
    co_split =
      (fun n k ->
         incr splits;
         if splittable k then
           Some
             (Seq.map (child n k) (List.to_seq [zero; succ (PVar (k ^ "'"))]))
         else
           None) }
  in
  let limits =
    { lm_depth = depth; lm_size = size; lm_clauses = clauses;
      lm_work = work_limit }
  in
  let cover = walk_cover limits ~charged oracle root in
  (cover, !visits)

(* Each leaf as "<ordinal> <targets> <stop>", its candidate checked to be
   its targets, and none at the root alone. *)
let show_leaves label cover =
  List.map
    (fun lf ->
       if (lf.lf_visit <> None) && not lf.lf_visited then
         report (label ^ ": a candidate of a leaf not visited") "none"
           "a candidate";
       begin match lf.lf_visit with
       | Some v when v.vs_candidate <> show_targets lf.lf_targets ->
          report (label ^ ": candidate of a leaf") (show_targets lf.lf_targets)
            v.vs_candidate
       | Some _ -> ()
       | None ->
          if List.length cover.cv_leaves > 1 then
            report (label ^ ": a leaf with no candidate") "a candidate" "none"
       end;
       Printf.sprintf "%d %s %s" lf.lf_ordinal (show_targets lf.lf_targets)
         (string_of_stop lf.lf_stop))
    cover.cv_leaves

let check_cover label expected cover =
  check_names label expected (show_leaves label cover)

(* [ev]: [ev0] at [O], [evSS] at [S(S(n))]; a variable or the [S] of one
   meets [S(S(n))] at a residual of a variable against [S(n)] or [S(S(n))],
   a demand. *)
let ev_visit ?(size = 1) targets =
  match targets with
  | [PVar k] | [PCtor ("S", [], [PVar k])] ->
     mock_visit ~size [k] targets
  | _ -> mock_visit ~size [] targets

let () =
  let (cover, _) = mock_walk ~visit:(fun t -> ev_visit t) [PVar "n"] in
  check_cover "ev"
    ["1 O no demand"; "2 SO no demand"; "3 SSn'' no demand"] cover;
  check_int "ev: charge" 3 cover.cv_size;
  check_int "ev: work" 5 cover.cv_work

(* Ordinals in breadth-first order: of [(a, b)] split at [a], the child at
   [O] is split again at [b], and the child at [S(a')] is a leaf; it comes
   first, before the children of its sibling. *)
let () =
  let visit targets =
    match targets with
    | [PVar a; _] -> mock_visit [a] targets
    | [PCtor ("O", _, _); PVar b] -> mock_visit [b] targets
    | _ -> mock_visit [] targets
  in
  let (cover, _) = mock_walk ~visit [PVar "a"; PVar "b"] in
  check_cover "breadth-first ordinals"
    ["1 Sa',b no demand"; "2 O,O no demand"; "3 O,Sb' no demand"] cover

(* The leftmost demanded variable of the targets is split, whatever the
   order of the demands, and a demanded variable that may not be split is
   passed over, a residual of its candidate. *)
let () =
  let visit targets =
    match targets with
    | [PVar a; PVar b] -> mock_visit [b; a] targets
    | _ -> mock_visit [] targets
  in
  let (cover, _) = mock_walk ~visit [PVar "a"; PVar "b"] in
  check_cover "leftmost demanded variable"
    ["1 O,b no demand"; "2 Sa',b no demand"] cover;
  let (cover, _) =
    mock_walk ~splittable:(fun x -> x <> "a") ~visit [PVar "a"; PVar "b"]
  in
  check_cover "leftmost splittable demanded variable"
    ["1 a,O no demand"; "2 a,Sb' no demand"] cover;
  let (cover, _) =
    mock_walk ~splittable:(fun _ -> false) ~visit [PVar "a"; PVar "b"]
  in
  check_cover "no splittable demanded variable" ["1 a,b no demand"] cover

(* Depth: at one layer the second split of [ev] is refused, and at none the
   root stays alone; a variable at the limit is not split, though it is
   demanded and may be split. *)
let () =
  let (cover, _) = mock_walk ~depth:1 ~visit:(fun t -> ev_visit t) [PVar "n"] in
  check_cover "depth 1" ["1 O no demand"; "2 Sn' depth"] cover;
  let (cover, _) = mock_walk ~depth:0 ~visit:(fun t -> ev_visit t) [PVar "n"] in
  check_cover "depth 0" ["1 n depth"] cover;
  check_int "depth 0: no charge" 0 cover.cv_size

(* A split is atomic: where the children together exceed the size
   allowance, the node stays a leaf and none of them is in the cover, the
   root included. *)
let () =
  let visit targets =
    ev_visit ~size:(if targets = [zero] then 5 else 1) targets
  in
  let (cover, _) = mock_walk ~size:5 ~visit [PVar "n"] in
  check_cover "atomic split" ["1 n size"] cover;
  check_int "atomic split: no charge" 0 cover.cv_size;
  let (cover, _) = mock_walk ~size:6 ~visit [PVar "n"] in
  check_cover "split within the allowance"
    ["1 O no demand"; "2 Sn' size"] cover;
  check_int "split within the allowance: charge" 6 cover.cv_size

(* The charge of the node split is taken out: within 10, the children of
   [S(n')] fit where [O], [S(O)] and [S(S(n''))] do, 4 + 3 + 3, and not
   with [S(n')] charged beside them, 4 + 6 + 3 + 3; at [S(S(n''))] of size
   4 they do not fit, 4 + 3 + 4. *)
let () =
  let visit last targets =
    let size =
      match targets with
      | [PCtor ("O", _, _)] -> 4
      | [PCtor ("S", _, [PVar _])] -> 6
      | [PCtor ("S", _, [PCtor ("S", _, _)])] -> last
      | _ -> 3
    in
    ev_visit ~size targets
  in
  let (cover, _) = mock_walk ~size:10 ~visit:(visit 3) [PVar "n"] in
  check_cover "charge replaced"
    ["1 O no demand"; "2 SO no demand"; "3 SSn'' no demand"] cover;
  check_int "charge replaced: size" 10 cover.cv_size;
  check_int "charge replaced: clauses" 3 cover.cv_clauses;
  let (cover, _) = mock_walk ~size:10 ~visit:(visit 4) [PVar "n"] in
  check_cover "charge over the allowance" ["1 O no demand"; "2 Sn' size"]
    cover;
  check_int "charge over the allowance: size" 10 cover.cv_size

(* Clauses: the clause allowance refuses a split as the size allowance
   does; a child with an unknown estimate makes the split inadmissible,
   whatever the allowances; with no clause allowance no split is made. *)
let () =
  let visit targets = ev_visit targets in
  let (cover, _) = mock_walk ~clauses:(Some 2) ~visit [PVar "n"] in
  check_cover "clause allowance" ["1 O no demand"; "2 Sn' clauses"] cover;
  check_int "clause allowance: clauses" 2 cover.cv_clauses;
  let visit targets =
    if targets = [succ zero] then mock_visit ~clauses:None [] targets
    else ev_visit targets
  in
  let (cover, _) = mock_walk ~visit [PVar "n"] in
  check_cover "unknown estimate of a child"
    ["1 O no demand"; "2 Sn' clauses"] cover;
  let (cover, visits) =
    mock_walk ~clauses:None ~visit:(fun t -> ev_visit t) [PVar "n"]
  in
  check_cover "no clause allowance" ["1 n clauses"] cover;
  check_int "no clause allowance: visits" 1 visits;
  let (cover, _) =
    mock_walk ~size:clause_estimate_cap
      ~visit:(fun t -> ev_visit ~size:clause_estimate_cap t) [PVar "n"]
  in
  check_cover "a charge at the cap fits no allowance" ["1 n size"] cover;
  (* the split of [S(n')] is over both allowances, and refused for its
     size *)
  let (cover, _) =
    mock_walk ~size:2 ~clauses:(Some 2) ~visit:(fun t -> ev_visit t)
      [PVar "n"]
  in
  check_cover "over both allowances" ["1 O no demand"; "2 Sn' size"] cover

(* The charging mode: conservatively the candidate with no survivor, at
   [S(O)], is charged, and with a predicate that skips it, not. *)
let () =
  let visit targets = ev_visit ~size:2 targets in
  let (cover, _) = mock_walk ~visit [PVar "n"] in
  check_int "conservative charge" 6 cover.cv_size;
  let (cover, _) =
    mock_walk ~charged:(fun _ candidate -> candidate <> "SO") ~visit
      [PVar "n"]
  in
  check_int "charge without a skipped candidate" 4 cover.cv_size;
  check_cover "charge without a skipped candidate: cover"
    ["1 O no demand"; "2 SO no demand"; "3 SSn'' no demand"] cover

(* Work: each node costs 10.  Within 35 the root and its two children are
   visited, and the first child of [S(n')] is not: [S(n')] and the queue
   behind it are leaves with the reason "work", in queue order, each with
   the candidate its parent's split made, and the node over the limit is
   never visited.  Within 9 the root itself is not visited. *)
let () =
  let work _ = 10 in
  let visit targets = ev_visit targets in
  let (cover, visits) = mock_walk ~work ~work_limit:35 ~visit [PVar "n"] in
  check_cover "work cutoff" ["1 O no demand"; "2 Sn' work"] cover;
  check_bool "work cutoff: leaves below the root" false
    (List.exists is_root cover.cv_leaves);
  check_int "work cutoff: visits" 3 visits;
  check_int "work cutoff: work" 30 cover.cv_work;
  check_int "work cutoff: charge" 2 cover.cv_size;
  let (cover, visits) = mock_walk ~work ~work_limit:9 ~visit [PVar "n"] in
  check_cover "work cutoff at the root" ["1 n work"] cover;
  check_bool "work cutoff at the root: the root, not visited" true
    (List.for_all (fun lf -> is_root lf && not lf.lf_visited)
       cover.cv_leaves);
  check_int "work cutoff at the root: visits" 0 visits;
  let visit targets =
    match targets with
    | [PVar a; _] -> mock_visit [a] targets
    | [_; PVar b] -> mock_visit [b] targets
    | _ -> mock_visit [] targets
  in
  let (cover, _) = mock_walk ~work ~work_limit:40 ~visit [PVar "a"; PVar "b"] in
  check_cover "work cutoff with a queue"
    ["1 O,b work"; "2 Sa',b work"] cover;
  (* within 30 the visit of the second child takes the last of the work,
     and the split of [S(n')] finds none left *)
  let (cover, visits) =
    mock_walk ~work ~work_limit:30 ~visit:(fun t -> ev_visit t) [PVar "n"]
  in
  check_cover "work exactly at the limit" ["1 O no demand"; "2 Sn' work"]
    cover;
  check_int "work exactly at the limit: visits" 3 visits;
  check_int "work exactly at the limit: work" 30 cover.cv_work

(* The work of a child is charged before it is built: with each node at 1
   and each child at 5, the cover of [ev] costs the five visits and the
   four children.  Within 5 the root is visited and its first child is not
   built; within 17 the second split is cut off before its first child: the
   node split is a leaf with the reason "work", visited. *)
let () =
  let visit targets = ev_visit targets in
  let builds = ref 0 in
  let (cover, _) = mock_walk ~child_work:5 ~builds ~visit [PVar "n"] in
  check_int "child work: work" (5 + 4 * 5) cover.cv_work;
  check_int "child work: builds" 4 !builds;
  let builds = ref 0 in
  let (cover, _) =
    mock_walk ~child_work:5 ~work_limit:5 ~builds ~visit [PVar "n"]
  in
  check_cover "child work over the limit at the root" ["1 n work"] cover;
  check_int "child work over the limit at the root: builds" 0 !builds;
  check_int "child work over the limit at the root: work" 1 cover.cv_work;
  check_bool "child work over the limit at the root: visited" true
    (List.for_all (fun lf -> lf.lf_visited) cover.cv_leaves);
  let builds = ref 0 in
  let (cover, _) =
    mock_walk ~child_work:5 ~work_limit:17 ~builds ~visit [PVar "n"]
  in
  check_cover "child work over the limit"
    ["1 O no demand"; "2 Sn' work"] cover;
  check_int "child work over the limit: builds" 2 !builds

(* A split cut off between its children: within 10, the root's visit and
   the first child, built and visited, leave 3, and the second child is
   not built.  The split is refused, the root is a leaf with the reason
   "work", and the child built is in no leaf. *)
let () =
  let visit targets = ev_visit targets in
  let builds = ref 0 in
  let (cover, visits) =
    mock_walk ~child_work:5 ~work_limit:10 ~builds ~visit [PVar "n"]
  in
  check_cover "split cut off between children" ["1 n work"] cover;
  check_int "split cut off between children: builds" 1 !builds;
  check_int "split cut off between children: visits" 2 visits;
  check_int "split cut off between children: work" 7 cover.cv_work;
  check_int "split cut off between children: charge" 0 cover.cv_size

(* Nothing about a split is asked beyond the limits: at depth 0, and where
   the root's visit spends all the work, [co_split] is not called; at depth
   1 it is called once, for the root, and not for [S(n')], whose variable
   is at the limit. *)
let () =
  let visit targets = ev_visit targets in
  let splits = ref 0 in
  let (cover, _) = mock_walk ~depth:0 ~splits ~visit [PVar "n"] in
  check_cover "no split asked at depth 0" ["1 n depth"] cover;
  check_int "no split asked at depth 0: calls" 0 !splits;
  let splits = ref 0 in
  let (cover, _) = mock_walk ~work_limit:1 ~splits ~visit [PVar "n"] in
  check_cover "no split asked with no work left" ["1 n work"] cover;
  check_int "no split asked with no work left: calls" 0 !splits;
  let splits = ref 0 in
  let (_, _) = mock_walk ~depth:1 ~splits ~visit [PVar "n"] in
  check_int "no split asked at the depth limit: calls" 1 !splits

(* A child that is not represented ends its split, and the next variable
   is tried: of [(a, b)], both demanded, the split at [a] stops at its
   first child, [O], which is not represented, and [b] is split.  Where
   no variable has a represented split, the node is a leaf with the reason
   "no demand", or "depth" where a demanded variable is at the limit,
   though it may not be split. *)
let () =
  let visit targets =
    match targets with
    | [PVar a; PVar b] -> mock_visit [a; b] targets
    | _ -> mock_visit [] targets
  in
  let represented = function [PCtor ("O", _, _); _] -> false | _ -> true in
  let builds = ref 0 in
  let (cover, _) =
    mock_walk ~represented ~builds ~visit [PVar "a"; PVar "b"]
  in
  check_cover "unrepresented child"
    ["1 a,O no demand"; "2 a,Sb' no demand"] cover;
  check_int "unrepresented child: builds" 3 !builds;
  let (cover, _) =
    mock_walk ~represented:(fun _ -> false) ~visit [PVar "a"; PVar "b"]
  in
  check_cover "no represented split" ["1 a,b no demand"] cover;
  let (cover, _) =
    mock_walk ~depth:1 ~splittable:(fun x -> x = "n")
      ~visit:(fun t -> ev_visit t) [PVar "n"]
  in
  check_cover "a demanded variable at the limit"
    ["1 O no demand"; "2 Sn' depth"] cover

(* A split refused by the size allowance leaves its node a leaf, and a
   split whose visits the work cut off adds no leaf of its children.  A
   root that the work stopped before its visit is not visited. *)
let () =
  let visit targets =
    ev_visit ~size:(if targets = [zero] then 5 else 1) targets
  in
  let (cover, _) = mock_walk ~size:5 ~visit [PVar "n"] in
  check_cover "refused split" ["1 n size"] cover;
  let visit targets = ev_visit targets in
  let (cover, _) =
    mock_walk ~work:(fun _ -> 10) ~work_limit:35 ~visit [PVar "n"]
  in
  check_cover "split cut off" ["1 O no demand"; "2 Sn' work"] cover;
  let (cover, _) =
    mock_walk ~work:(fun _ -> 10) ~work_limit:9 ~visit [PVar "n"]
  in
  check_bool "root not visited" false
    (List.exists (fun lf -> lf.lf_visited) cover.cv_leaves)

(* A cover over a parameterized index type, [Lst] of [lst_template] at the
   parameter [B]: a node is its targets and its variables, a split of [k]
   puts [nil B] or [cons B k1 k2] in its place, and a visit matches the
   template put at the node.  [cons B x l] demands a split of [l], whose
   children [cons B x (nil B)] and [cons B x (cons B y t)] are leaves; every
   candidate rule is closed. *)
let () =
  let guard x ty = Informative (x, Some (has_type x ty)) in
  let list_b = App (c "list", Var "B") in
  let visit (targets, variables) =
    let at =
      template_at_targets (refresh_template lst_template) ~params:["B"]
        ~variables ~targets
    in
    let survivors = survivors at targets in
    { vs_demands =
        List.concat_map
          (fun (_, _, residual) ->
             List.filter_map
               (function (PVar k, PCtor _) -> Some k | _ -> None)
               residual)
          survivors;
      vs_size = 1; vs_clauses = Some 1;
      vs_candidate = node_rule at survivors }
  in
  let split (targets, variables) k =
    let (k1, k2) = (k ^ "1", k ^ "2") in
    let others =
      List.filter (function Informative (x, _) -> x <> k | _ -> true)
        variables
    in
    [(List.map (subst_pat k (nil (Var "B"))) targets, others);
     (List.map (subst_pat k (cons (Var "B") (PVar k1) (PVar k2))) targets,
      others @ [guard k1 (Var "B"); guard k2 list_b])]
  in
  let oracle = {
    co_targets = fst; co_work = (fun _ -> 1); co_visit = visit;
    co_split =
      (fun node k ->
         Some
           (Seq.map
              (fun child -> { ch_work = 1; ch_build = (fun () -> Some child) })
              (List.to_seq (split node k)))) }
  in
  let limits =
    { lm_depth = 2; lm_size = 100; lm_clauses = Some 100; lm_work = 100 }
  in
  let cover =
    walk_cover limits ~charged:(fun _ _ -> true) oracle
      ([PVar "l"], [guard "l" list_b])
  in
  check_names "parameterized cover"
    ["1 PCtor(nil; B; ) no demand";
     "2 PCtor(cons; B; PVar l1, PCtor(nil; B; )) no demand";
     "3 PCtor(cons; B; PVar l1, PCtor(cons; B; PVar l21, PVar l22)) \
      no demand"]
    (List.map
       (fun lf ->
          Printf.sprintf "%d %s %s" lf.lf_ordinal
            (String.concat "; " (List.map string_of_pat lf.lf_targets))
            (string_of_stop lf.lf_stop))
       cover.cv_leaves);
  List.iter
    (fun lf ->
       match lf.lf_visit with
       | Some v ->
          closed ("parameterized cover, leaf " ^ string_of_int lf.lf_ordinal)
            v.vs_candidate
       | None -> report "parameterized cover" "a candidate" "none")
    cover.cv_leaves

(* Refreshing a cover: every variable gets a fresh name with its stem, the
   same in the targets, in the demands, in the variables with their guards,
   in the recursive entries and as a binder of the rule. *)
let () =
  let rule = mk_forall "var_0_n_3" type_any (has_type "var_0_n_3" (c "nat")) in
  let candidate =
    { cd_variables = [Informative ("var_0_n_3", Some (has_type "var_0_n_3"
                                                         (c "nat")))];
      cd_survivors = ["S"]; cd_eliminated = 1; cd_solved = 0;
      cd_fields = { sf_solved = 0; sf_weaker = 0 };
      cd_dependent = false;
      cd_recursive =
        [{ re_family = "ev"; re_subject = Some "var_0_n_3";
           re_same_params = true; re_indices = Some [PVar "var_0_n_3"] }];
      cd_states_nothing = false; cd_side = false; cd_rule = rule }
  in
  let leaf ordinal targets visit =
    { lf_ordinal = ordinal; lf_targets = targets; lf_visited = true;
      lf_visit = visit; lf_stop = No_demand }
  in
  let cover =
    { cv_leaves =
        [leaf 1 [zero] None;
         leaf 2 [succ (PVar "var_0_n_3")]
           (Some { vs_demands = ["var_0_n_3"]; vs_size = 1;
                   vs_clauses = Some 1; vs_candidate = candidate })];
      cv_limits = { lm_depth = 2; lm_size = 1; lm_clauses = None;
                    lm_work = 1 };
      cv_size = 1; cv_clauses = 1; cv_work = 1 }
  in
  match (refresh_cover cover).cv_leaves with
  | [_; { lf_targets = [PCtor ("S", [], [PVar y])];
          lf_visit =
            Some { vs_demands = [y']; vs_candidate = refreshed; _ }; _ }] ->
     check_bool "refreshed: stem kept" true
       (y <> "var_0_n_3"
        && String.starts_with ~prefix:"var_0_n_" y && y = y');
     check_bool "refreshed: variables" true
       (refreshed.cd_variables
        = [Informative (y, Some (has_type y (c "nat")))]);
     check_bool "refreshed: recursive entries" true
       (refreshed.cd_recursive
        = [{ re_family = "ev"; re_subject = Some y; re_same_params = true;
             re_indices = Some [PVar y] }]);
     check_bool "refreshed: rule binder renamed with the variable" true
       (match refreshed.cd_rule with
        | Quant ("!", (z, _, body)) -> z = y && body = has_type z (c "nat")
        | _ -> false)
  | _ -> report "refreshed cover" "two leaves" "another shape"

(* Recursive occurrences and the emission of a rule at a pattern *)

let entry ?(same = true) family indices =
  { re_family = family; re_subject = None; re_same_params = same;
    re_indices = indices }

(* The recursive entries of an alternative are at its solutions, in the
   patterns and in the terms of stuck patterns alike. *)
let () =
  let f t = App (c "f", t) in
  let br = {
    (branch ["n"] [succ (succ (PVar "n"))]) with
    br_telescope =
      [Field ("n", nat_guard "n"); Payload (App (c "ev", Var "n"))];
    br_recursive =
      [entry "ev" (Some [PVar "n"]);
       entry "ev" (Some [PStuck (f (Var "n"))]);
       entry ~same:false "ev" None] } in
  check_bool "recursive entries at the solution" true
    ((alternative ~subject:None br ["n", PVar "k"] []).alt_recursive
     = [entry "ev" (Some [PVar "k"]);
        entry "ev" (Some [PStuck (f (Var "k"))]);
        entry ~same:false "ev" None])

(* The descent of index tuples.  [C] is a constructor of a coinductive
   type, which [finite_ctor] rejects. *)
let () =
  let finite_ctor d = d <> "C" in
  let descends a b = descends ~finite_ctor a b in
  let v x = PVar x in
  let f t = PStuck (App (c "f", t)) in
  let check label expected a b = check_bool label expected (descends a b) in
  check "ev" true [succ (succ (v "k"))] [v "k"];
  check "equal tuples" false [succ (v "k")] [succ (v "k")];
  check "fresh witness" false [succ (v "n")] [v "m"];
  check "duplicated variable" false [succ (succ (succ (succ (v "k"))))]
    [v "k"; v "k"];
  (* the mutual pair of [Up] and [Side]: each rule passes at its own split
     position, and their tuples grow *)
  check "Up(S x, y) to Side(x, S(S y))" false [succ (v "x"); v "y"]
    [v "x"; succ (succ (v "y"))];
  check "Side(x, S y) to Up(S(S x), y)" false [v "x"; succ (v "y")]
    [succ (succ (v "x")); v "y"];
  check "fewer positions" true [succ (v "x"); succ (v "y")] [v "x"];
  check "more positions" false [succ (succ (v "x"))] [v "x"; v "y"];
  check "a stuck antecedent counts one" true [f (Var "k"); succ (v "k")]
    [v "k"];
  check "a variable inside a stuck antecedent only" false
    [succ (succ (f (Var "k")))] [v "k"];
  check "a stuck consequent" false [succ (succ (v "k"))] [f (Var "k")];
  check "a coinductive constructor in the consequent" false
    [succ (succ (v "k"))] [PCtor ("C", [], [v "k"])];
  check "a coinductive constructor in the antecedent" false
    [PCtor ("C", [], [v "x"; v "s"])] [v "s"];
  check "the parameters of a constructor" true
    [cons (Var "A") (v "x") (v "l")] [v "l"];
  check "a variable of a parameter" true
    [cons (Var "A") (v "x") (v "l")] [v "A"];
  check "a variable of a parameter, twice" false
    [cons (Var "A") (v "x") (v "l")] [v "A"; v "A"];
  (* a tuple of another family of the block: the stuck index counts one,
     so that the antecedent is two and the consequent one *)
  check "a stuck antecedent beside a variable" true [f (Var "m"); v "k"]
    [v "k"];
  (* an application in a parameter counts its node: the antecedent is 9,
     list A 3 of it, and the consequent 8 *)
  check "an application in a parameter" true
    [cons (App (c "list", Var "A")) (v "x") (v "l")]
    [v "x"; succ (succ (succ (v "l")))]

(* The conditions of emission, in their order. *)
let () =
  let candidate = {
    cd_variables = []; cd_survivors = ["evSS"]; cd_eliminated = 1;
    cd_solved = 1; cd_fields = { sf_solved = 1; sf_weaker = 0 };
    cd_dependent = false;
    cd_recursive = [entry "ev" (Some [PVar "k"])];
    cd_states_nothing = false; cd_side = false; cd_rule = c "$True" } in
  let targets = [succ (succ (PVar "k"))] in
  let emission ?(finite = fun _ -> true) ?(targets = targets) cd =
    match emission ~finite ~ctor_inductive ~targets cd with
    | Ok () -> "yes"
    | Error reason -> reason
  in
  let check label expected cd = check_names label [expected] [emission cd] in
  check "ev(S(S(k)))" "yes" candidate;
  check "no simplification" "no simplification"
    { candidate with cd_eliminated = 0; cd_solved = 0 };
  check "solved only" "yes" { candidate with cd_eliminated = 0 };
  check "says nothing" "says nothing"
    { candidate with cd_states_nothing = true };
  check "an unknown occurrence" "recursion"
    { candidate with cd_recursive = [entry ~same:false "ev" None] };
  check "another instance of the parameters" "recursion"
    { candidate with
      cd_recursive = [entry ~same:false "ev" (Some [PVar "k"])] };
  check "a fresh witness" "recursion"
    { candidate with cd_recursive = [entry "ev" (Some [PVar "m"])] };
  check_names "a coinductive family" ["recursion"]
    [emission ~finite:(fun f -> f <> "ev") candidate];
  check_names "no descent at the targets" ["recursion"]
    [emission ~targets:[PVar "k"] candidate];
  check "not recursive" "yes" { candidate with cd_recursive = [] };
  check "dependent injectivity" "yes" { candidate with cd_dependent = true };
  check "side axiom" "side axiom" { candidate with cd_side = true };
  check "the first condition that fails" "says nothing"
    { candidate with cd_states_nothing = true; cd_dependent = true;
                     cd_recursive = [entry ~same:false "ev" None] };
  check "side axiom first" "side axiom"
    { candidate with cd_side = true; cd_eliminated = 0; cd_solved = 0 }

(* A data family, [vec A n] with [vnil] and [vcons], at the leaf [S(k)]:
   [vnil] clashes, and [vcons] solves its index field [n] and ends with the
   equation of the subject [X] with its spine at the solution.  The
   occurrence of the family is the typing atom of the field [u], whose entry
   has [u] as its subject, and it descends from the targets, so the rule is
   emitted; its consequent keeps the guard [Nat(k)] where the antecedent
   does not state it.  Where no constructor survives, as for [fin] at [O],
   the rule is the negated typing atom of the subject. *)
let () =
  let a = Var "A" in
  let vec_entry n =
    { re_family = "vec"; re_subject = Some "u"; re_same_params = true;
      re_indices = Some [n] } in
  let vnil = { (branch [] [zero]) with
               br_ctor = "vnil"; br_spine = Some (App (c "vnil", a)) } in
  let vcons = {
    br_ctor = "vcons";
    br_telescope =
      [Field ("n", nat_guard "n"); Field ("x", has_type "x" a);
       Field ("u", has_type "u" (vec a (Var "n")))];
    br_indices = [succ (PVar "n")];
    br_spine =
      Some (mk_long_app (c "vcons") [a; Var "n"; Var "x"; Var "u"]);
    br_recursive = [vec_entry (PVar "n")];
    br_computed = [] } in
  let targets = [succ (PVar "k")] in
  let k = Var "k" in
  check_match "vnil at S(k)" targets vnil Clash;
  check_match "vcons at S(k)" targets vcons (Match (["n", PVar "k"], []));
  let alt = alternative ~subject:(Some "X") vcons ["n", PVar "k"] [] in
  check_alternative "vcons at S(k)"
    { alt_links =
        [Conjunct (nat_guard "k"); Witness "x"; Conjunct (has_type "x" a);
         Witness "u"; Conjunct (has_type "u" (vec a k))];
      alt_equations =
        [mk_eq (Var "X") (mk_long_app (c "vcons") [a; k; Var "x"; Var "u"])];
      alt_recursive = [vec_entry (PVar "k")] }
    alt;
  let candidate = {
    cd_variables = []; cd_survivors = ["vcons"]; cd_eliminated = 1;
    cd_solved = 1; cd_fields = { sf_solved = 1; sf_weaker = 0 };
    cd_dependent = false;
    cd_recursive = alt.alt_recursive;
    cd_states_nothing = false; cd_side = false; cd_rule = c "$True" } in
  check_bool "vcons at S(k): emitted" true
    (emission ~finite:(fun _ -> true) ~ctor_inductive ~targets candidate
     = Ok ());
  check_bool "vcons at S(k): no descent at the root" true
    (emission ~finite:(fun _ -> true) ~ctor_inductive ~targets:[PVar "k"]
       candidate
     = Error "recursion");
  let atom = has_type "X" (vec a (App (c "S", k))) in
  let spine_eq =
    mk_eq (Var "X") (mk_long_app (c "vcons") [a; k; Var "x"; Var "u"]) in
  let fields =
    mk_exists "x" type_any
      (mk_and (has_type "x" a)
         (mk_exists "u" type_any (mk_and (has_type "u" (vec a k)) spine_eq)))
  in
  check_term "vcons at S(k): rule"
    (mk_impl atom (mk_and (nat_guard "k") fields))
    (rule ~outer:Fun.id ~atom (at_pattern [alt]));
  check_term "vcons at S(k): rule under the guard of k"
    (mk_impl atom fields)
    (rule ~outer:Fun.id ~atom (at_pattern ~premises:[nat_guard "k"] [alt]));
  let fin_atom = has_type "X" (App (c "fin", c "O")) in
  check_term "fin at O: no survivor" (mk_not fin_atom)
    (rule ~outer:Fun.id ~atom:fin_atom (at_pattern []))

(* The occurrences of a data family that a field's type names where its
   guard is no typing atom of the family: nested in another type, as
   [list (tree A n)], whose guard is the typing atom of [list], or under a
   binder, as [forall k, tree A k], whose guard is the typing atom of a
   lifted type.  The translation gives each field an entry that nothing is
   known of, with the field as its subject; the alternative at [S(k)] keeps
   it, and the rule is not emitted.  Without the entry, the guard of the
   lifted type mentions no family and the rule would be emitted. *)
let () =
  let a = Var "A" in
  let tree n = App (App (c "tree", a), n) in
  let unknown =
    { re_family = "tree"; re_subject = Some "l"; re_same_params = false;
      re_indices = None } in
  let node guard recursive = {
    (branch ["n"; "l"] [succ (PVar "n")]) with
    br_ctor = "node";
    br_telescope = [Field ("n", nat_guard "n"); Field ("l", guard)];
    br_spine = Some (mk_long_app (c "node") [a; Var "n"; Var "l"]);
    br_recursive = recursive } in
  let emitted br =
    let alt = alternative ~subject:(Some "X") br ["n", PVar "k"] [] in
    let candidate = {
      cd_variables = []; cd_survivors = ["node"]; cd_eliminated = 1;
      cd_solved = 1; cd_fields = { sf_solved = 1; sf_weaker = 0 };
      cd_dependent = false;
      cd_recursive = alt.alt_recursive;
      cd_states_nothing = false; cd_side = false; cd_rule = c "$True" } in
    (alt.alt_recursive,
     match
       emission ~finite:(fun _ -> true) ~ctor_inductive
         ~targets:[succ (PVar "k")] candidate
     with
     | Ok () -> "yes"
     | Error reason -> reason)
  in
  let check label guard recursive (entries, reason) =
    let (entries', reason') = emitted (node guard recursive) in
    check_bool (label ^ ": entries") true (entries' = entries);
    check_names (label ^ ": emission") [reason] [reason']
  in
  let nested = has_type "l" (App (c "list", tree (Var "n"))) in
  let lifted = has_type "l" (App (c "$_type_1", a)) in
  check "a nested occurrence" nested [unknown] ([unknown], "recursion");
  check "an occurrence in a lifted type" lifted [unknown]
    ([unknown], "recursion");
  check "a lifted type without its entry" lifted [] ([], "yes")

(******************************************************************************)
(* The local fact of a hypothesis *)

(* Whether a match simplifies the generic branch at the same targets: a
   solved field does; a residual equation of the generic branch that the
   match drops does, and an equation of two equal terms counts on neither
   side; a match that keeps every equation does not. *)
let () =
  let simplified label targets br expected =
    match run targets br with
    | (Match (solved, residual), _) ->
       check_bool label expected (simplifies ~targets br solved residual)
    | (Clash, _) -> report label "a match" "Clash"
  in
  simplified "a solved field" [stuck "i"] packet true;
  simplified "an unsolved residual" [stuck "k"]
    (branch ["n"] [succ (PVar "n")]) false;
  simplified "an equal index" [zero] (branch [] [zero]) false;
  simplified "a repeated residual dropped"
    [succ (stuck "k"); succ (stuck "k")]
    (branch [] [succ (stuck "m"); succ (stuck "m")]) true;
  simplified "a residual kept" [succ (stuck "k")]
    (branch [] [succ (stuck "m")]) false

(* The alternatives of [fin] at [S n], with the subject [h]: [F1 n] with no
   witness, and [FS n y] with the witness [y]. *)
let fin_guard y = has_type y (App (c "fin", c "n"))
let at_f1 = { alt_links = [Conjunct (nat_guard "n")];
              alt_equations = [mk_eq (c "h") (App (c "F1", c "n"))];
              alt_recursive = [] }
let at_fs = { alt_links =
                [Conjunct (nat_guard "n"); Witness "y";
                 Conjunct (fin_guard "y")];
              alt_equations =
                [mk_eq (c "h") (mk_long_app (c "FS") [c "n"; Var "y"])];
              alt_recursive = [] }

let show_local_fact = function
  | Full_fact fm -> "Full_fact " ^ string_of_coqterm fm
  | Common_fact (why, fm) ->
     "Common_fact (" ^ why ^ ", " ^ string_of_coqterm fm ^ ")"
  | No_fact why -> "No_fact " ^ why

let check_local_fact label expected actual =
  if expected <> actual then
    report label (show_local_fact expected) (show_local_fact actual)

let unbounded =
  { ll_survivors = 2; ll_layers = 8; ll_size = max_int; ll_clauses = Some 256 }

(* A layer of the node [node] at [targets], of a family of [constructors]
   constructors, whose trials consulted the equalities [used], each in a
   trial of its own. *)
let layer ?(constructors = 2) ?(stated = []) ?(used = [])
      ?(targets = [succ (succ (PVar "k"))]) node survivors =
  { ly_node = node; ly_targets = targets; ly_constructors = constructors;
    ly_stated = stated; ly_survivors = survivors;
    ly_used =
      List.map (fun e -> { local_eqs = [e]; dependent_injectivity = false })
        used }

(* The fact of a hypothesis whose survivors are [survivors], with no layer
   below its first. *)
let lone_fact limits ~constructors ~stated survivors =
  (local_fact limits ~finite:(fun _ -> true) ~ctor_inductive
     ~local_eqs:no_local_equalities (fun () _ -> No_layer)
     (layer ~constructors ~stated () survivors))
    .lc_fact

(* The full fact of [fin (S n)] with the typing of [n] stated by the
   problem: the two alternatives without it, in constructor order, the
   witness of the second inside it. *)
let fin_fact =
  mk_or (mk_eq (c "h") (App (c "F1", c "n")))
    (mk_exists "y" type_any
       (mk_and (fin_guard "y")
          (mk_eq (c "h") (mk_long_app (c "FS") [c "n"; Var "y"]))))

let () =
  let fact ?(limits = unbounded) ?(constructors = 2) ?(stated = [])
        survivors =
    lone_fact limits ~constructors ~stated survivors
  in
  check_local_fact "no survivor" (Full_fact (c "$False")) (fact []);
  check_local_fact "fin at S n"
    (Full_fact fin_fact)
    (fact ~stated:[nat_guard "n"] [(at_f1, true); (at_fs, true)]);
  (* without the typing stated, the guard of [n] is shared and hoisted *)
  check_local_fact "fin at S n, the guard hoisted"
    (Full_fact (mk_and (nat_guard "n") fin_fact))
    (fact [(at_f1, true); (at_fs, true)]);
  (* a constructor clashed: one survivor of two, no simplification needed *)
  check_local_fact "a clash"
    (Full_fact (formula_of_alternative at_fs))
    (fact [(at_fs, false)]);
  (* one constructor: its alternative whatever the match *)
  check_local_fact "one constructor"
    (Full_fact (formula_of_alternative at_fs))
    (fact ~constructors:1 [(at_fs, false)]);
  (* every survivor as generic as the inverse: the common conjuncts *)
  check_local_fact "no simplification"
    (Common_fact ("no simplification", nat_guard "n"))
    (fact [(at_f1, false); (at_fs, false)]);
  check_local_fact "no simplification, nothing common"
    (No_fact "no simplification; no common conjunct")
    (fact ~stated:[nat_guard "n"] [(at_f1, false); (at_fs, false)]);
  (* an alternative that states only what the problem states *)
  let stated_only = { alt_links = [Conjunct (nat_guard "n")];
                      alt_equations = []; alt_recursive = [] } in
  check_local_fact "says nothing" (No_fact "says nothing")
    (fact ~constructors:1 ~stated:[nat_guard "n"] [(stated_only, false)])

(* The survivor bound at its boundary, and the fallback to the conjuncts
   common to the survivors, which mention no witness. *)
let () =
  let third =
    { at_fs with
      alt_links =
        [Conjunct (nat_guard "n"); Witness "z"; Conjunct (nat_guard "z")] }
  in
  let survivors = [(at_f1, true); (at_fs, true); (third, true)] in
  let fact n =
    lone_fact { unbounded with ll_survivors = n } ~constructors:3 ~stated:[]
      survivors
  in
  (match fact 3 with
   | Full_fact _ -> ()
   | other ->
      report "three survivors at 3" "Full_fact" (show_local_fact other));
  check_local_fact "three survivors at 2"
    (Common_fact ("survivors", nat_guard "n")) (fact 2);
  check_local_fact "two survivors at 1"
    (Common_fact ("survivors", nat_guard "n"))
    (lone_fact { unbounded with ll_survivors = 1 } ~constructors:2
       ~stated:[] [(at_f1, true); (at_fs, true)])

(* The size and the clause bounds at their boundaries: the record is
   measured from its parts as its formula measures, and one node or one
   clause over falls back to the common conjuncts, and over those to
   nothing.  No allowance, the estimate of the generic inverse unknown, is
   no fact, for the estimate. *)
let () =
  let full = mk_and (nat_guard "n") fin_fact in
  let survivors = [(at_f1, true); (at_fs, true)] in
  let fact limits = lone_fact limits ~constructors:2 ~stated:[] survivors in
  let n = size full in
  let clauses =
    match clause_estimate Positive full with
    | Some (k, _) -> k
    | None -> report "the estimate of the fact" "Some" "None"; 0
  in
  check_int "the clauses of fin at S n" 3 clauses;
  check_local_fact "size at the bound" (Full_fact full)
    (fact { unbounded with ll_size = n });
  check_local_fact "size over the bound"
    (Common_fact ("size", nat_guard "n"))
    (fact { unbounded with ll_size = n - 1 });
  check_local_fact "the common record over the size bound"
    (No_fact "size; common size")
    (fact { unbounded with ll_size = size (nat_guard "n") - 1 });
  check_local_fact "clauses at the bound" (Full_fact full)
    (fact { unbounded with ll_clauses = Some clauses });
  check_local_fact "clauses over the bound"
    (Common_fact ("clauses", nat_guard "n"))
    (fact { unbounded with ll_clauses = Some (clauses - 1) });
  check_local_fact "the common record over the clause bound"
    (No_fact "clauses; common clauses")
    (fact { unbounded with ll_clauses = Some 0 });
  check_local_fact "no allowance"
    (No_fact "estimate; common estimate")
    (fact { unbounded with ll_clauses = None })

(* The conjuncts common to one alternative are its conjuncts that mention
   none of its witnesses; [shared_conjuncts] moves none out of one. *)
let () =
  check_bool "common conjuncts of one alternative" true
    (common_conjuncts [at_fs] = [nat_guard "n"]);
  check_bool "shared conjuncts of one alternative" true
    (shared_conjuncts [at_fs] = []);
  check_bool "common conjuncts of none" true (common_conjuncts [] = [])

(******************************************************************************)
(* The chain of a local fact *)

(* The atom [<p>(k)] of a layer. *)
let atom p = App (c p, Var "k")

(* An alternative that states the atom [<p>(k)], under the witness [y]
   where it is given, with the recursive entries [entries]. *)
let stating ?witness p entries =
  { alt_links =
      (match witness with Some y -> [Witness y] | None -> [])
      @ [Conjunct (atom p)];
    alt_equations = []; alt_recursive = entries }

(* An entry of the family [family] at [k], which descends from the targets
   [S (S k)] of every layer below. *)
let down family = entry family (Some [PVar "k"])

(* The chain from the layer [root], each entry of the family [f] offered the
   layer [List.assoc f layers], with [No_layer] for a family not there and
   [Refused] for one in [refused]; the families offered, in order. *)
let chain ?(limits = unbounded) ?(finite = fun _ -> true) ?(refused = [])
      ?(local_eqs = no_local_equalities) layers root =
  let offered = ref [] in
  let offer _ re =
    offered := re.re_family :: !offered;
    if List.mem re.re_family refused then Refused
    else
      match List.assoc_opt re.re_family layers with
      | Some l -> Layer l
      | None -> No_layer
  in
  let result = local_fact limits ~finite ~ctor_inductive ~local_eqs offer root
  in
  (result, List.rev !offered)

let show_chain (result, offered) =
  show_local_fact result.lc_fact
  ^ " layers=" ^ String.concat "," (List.map (fun l -> l.ly_node)
                                      result.lc_layers)
  ^ " eqs=" ^ String.concat "," result.lc_equalities
  ^ " cut=" ^ Option.value ~default:"-" result.lc_cut
  ^ " offered=" ^ String.concat "," offered

let check_chain label expected actual =
  if show_chain actual <> expected then
    report label expected (show_chain actual)

let conj = function
  | [] -> c "$True"
  | xs -> join_right mk_and xs

(* Breadth-first, in telescope order: the root [r] with the witness [y]
   and the entries [a] and [b]; [a] with the entry [c], [b] with [d].  The
   layers below a survivor close its alternative, inside its witness and
   after its own conjuncts, in the order attached.  The budget counts the
   root, and the fields left at the budget are not expanded. *)
let () =
  let single ?used p entries =
    layer ?used p [(stating p entries, true)]
  in
  let layers =
    [("a", single ~used:["e2"] "a" [down "c"]);
     ("b", single ~used:["e3"] "b" [down "d"]);
     ("c", single "c" []); ("d", single "d" [])]
  in
  let root =
    layer ~used:["e1"] "r"
      [(stating ~witness:"y" "r" [down "a"; down "b"], true)]
  in
  let fact layers = mk_exists "y" type_any (mk_and (atom "r") (conj layers))
  in
  let full layers = "Full_fact " ^ string_of_coqterm (fact layers) in
  let a_c = mk_and (atom "a") (atom "c") and b_d = mk_and (atom "b") (atom "d")
  in
  check_chain "breadth-first"
    (full [a_c; b_d] ^ " layers=r,a,b,c,d eqs=e1,e2,e3 cut=-"
     ^ " offered=a,b,c,d")
    (chain layers root);
  check_chain "a budget of 4"
    (full [a_c; atom "b"]
     ^ " layers=r,a,b,c eqs=e1,e2,e3 cut=layers offered=a,b,c")
    (chain ~limits:{ unbounded with ll_layers = 4 } layers root);
  check_chain "a budget of 2"
    (full [atom "a"] ^ " layers=r,a eqs=e1,e2 cut=layers offered=a")
    (chain ~limits:{ unbounded with ll_layers = 2 } layers root);
  check_chain "a budget of 1"
    ("Full_fact " ^ string_of_coqterm
                      (mk_exists "y" type_any (atom "r"))
     ^ " layers=r eqs=e1 cut=layers offered=")
    (chain ~limits:{ unbounded with ll_layers = 1 } layers root);
  check_chain "a budget of 0"
    "No_fact layers layers= eqs= cut=- offered="
    (chain ~limits:{ unbounded with ll_layers = 0 } layers root);
  (* the first layer that is not affordable stops the walk: the layers
     attached before it are kept, and no later field is offered *)
  check_chain "the work refused"
    (full [atom "a"] ^ " layers=r,a eqs=e1,e2 cut=work offered=a,b")
    (chain ~refused:["b"] layers root);
  let size_of layers = size (fact layers) in
  check_chain "the size at the bound"
    (full [a_c; b_d] ^ " layers=r,a,b,c,d eqs=e1,e2,e3 cut=-"
     ^ " offered=a,b,c,d")
    (chain ~limits:{ unbounded with ll_size = size_of [a_c; b_d] }
       layers root);
  check_chain "the size over the bound at b"
    (full [atom "a"] ^ " layers=r,a eqs=e1,e2 cut=size offered=a,b")
    (chain
       ~limits:{ unbounded with ll_size = size_of [atom "a"; atom "b"] - 1 }
       layers root);
  check_chain "the clauses over the bound at b"
    (full [atom "a"] ^ " layers=r,a eqs=e1,e2 cut=clauses offered=a,b")
    (chain ~limits:{ unbounded with ll_clauses = Some 2 } layers root);
  (* the first layer over its allowances keeps its fallback *)
  check_chain "the root over the size bound"
    "No_fact size; common size layers= eqs= cut=- offered="
    (chain ~limits:{ unbounded with ll_size = 1 } layers root)

(* A layer with no survivor below single survivors makes the whole fact
   $False, named after the layers from the root to it alone; a layer with
   no record, and an entry with no layer, attach nothing, and the
   equalities of their trials are not in the name. *)
let () =
  let root =
    layer ~used:["e1"] "r"
      [(stating "r" [down "a"; down "n"; down "s"; down "b"], true)]
  in
  let layers =
    [("a", layer ~used:["e2"] "a" [(stating "a" [], true)]);
     ("s", layer ~used:["e4"] "s"
             [({ alt_links = []; alt_equations = []; alt_recursive = [] },
               true)]);
     ("b", layer ~used:["e3"] "b" [])]
  in
  check_chain "nothing survives"
    "Full_fact $False layers=r,b eqs=e1,e3 cut=- offered=a,n,s,b"
    (chain layers root);
  (* without the impossible layer: a layer that says nothing and the entry
     of no layer leave the fact of r and a *)
  check_chain "says nothing, no layer"
    ("Full_fact "
     ^ string_of_coqterm (mk_and (atom "r") (atom "a"))
     ^ " layers=r,a eqs=e1,e2 cut=- offered=a,n,s,b")
    (chain (List.remove_assoc "b" layers) root);
  (* $False needs its own allowance only *)
  check_chain "nothing survives, the root at its size"
    "Full_fact $False layers=r,b eqs=e3 cut=- offered=b"
    (chain ~limits:{ unbounded with ll_size = size (atom "r") } layers
       (layer "r" [(stating "r" [down "b"], true)]))

(* A layer of two survivors and a layer of common conjuncts are attached
   and not descended into; neither is an entry that is unknown, at other
   parameters, of a family that is not finite or that does not descend. *)
let () =
  let root =
    layer "r"
      [(stating "r"
          [down "two"; down "common"; entry "u" None;
           entry ~same:false "p" (Some [PVar "k"]); down "inf";
           entry "grow" (Some [succ (succ (PVar "k"))]);
           entry "fresh" (Some [PVar "m"])], true)]
  in
  let layers =
    [("two", layer "two" [(stating "x" [down "deep"], true);
                          (stating "z" [down "deep"], true)]);
     ("common",
      layer "common"
        [({ (stating "x" [down "deep"]) with
            alt_links = [Conjunct (atom "g"); Witness "w";
                         Conjunct (atom "x")] }, false);
         ({ (stating "z" [down "deep"]) with
            alt_links = [Conjunct (atom "g"); Witness "w";
                         Conjunct (atom "z")] }, false)]);
     ("deep", layer "deep" [(stating "deep" [], true)])]
  in
  check_chain "two survivors and the common conjuncts"
    ("Full_fact "
     ^ string_of_coqterm
         (mk_and (atom "r")
            (mk_and (mk_or (atom "x") (atom "z")) (atom "g")))
     ^ " layers=r,two,common eqs= cut=- offered=two,common")
    (chain ~finite:(fun f -> f <> "inf") layers root);
  (* every entry is offered where each condition holds *)
  check_chain "the conditions of descent"
    ("Full_fact " ^ string_of_coqterm (atom "r")
     ^ " layers=r eqs= cut=- offered=two,common,inf")
    (chain [] root)

(* A hypothesis of the targets, a stuck constant, counts as a variable in a
   chain: ev at S (S (S (S n))) descends to S (S n), and to n from there,
   but not to n twice; a stuck application does not descend, and
   [descends] itself, as [emission] asks it, keeps a stuck consequent
   opaque. *)
let () =
  let n = stuck "n" in
  let at targets family = entry family (Some targets) in
  let root =
    layer ~targets:[succ (succ (succ (succ n)))] "r"
      [(stating "r"
          [at [succ (succ n)] "a"; at [n; n] "twice";
           at [PStuck (App (c "f", Const "n"))] "app"], true)]
  in
  let layers =
    [("a", layer ~targets:[succ (succ n)] "a"
             [(stating "a" [at [n] "b"], true)]);
     ("b", layer ~targets:[n] "b" [(stating "b" [], true)])]
  in
  check_chain "a stuck constant descends"
    ("Full_fact "
     ^ string_of_coqterm
         (mk_and (atom "r") (mk_and (atom "a") (atom "b")))
     ^ " layers=r,a,b eqs= cut=- offered=a,b")
    (chain layers root);
  check_bool "descends keeps a stuck consequent opaque" false
    (descends ~finite_ctor:(fun _ -> true) [succ (succ n)] [n])

(* The descent of a chain is measured at the unfolding of the targets and
   of the indices: with k = S (S m) and m = S (S p), ev at k, matched
   through the first, descends to m, and m to p, which as written are of
   the size of k; the equalities read by the measure alone are not in the
   name.  An entry whose unfolded indices are no smaller does not
   descend. *)
let () =
  let k = stuck "k" and m = stuck "m" and p = stuck "p" in
  let local_eqs =
    prepare_local_equalities
      ["e1", k, succ (succ m); "e2", m, succ (succ p)]
  in
  let at targets family = entry family (Some targets) in
  let root =
    layer ~targets:[succ (succ k)] "r" [(stating "r" [at [k] "a"], true)]
  in
  let layers =
    [("a", layer ~used:["e1"] ~targets:[k] "a"
             [(stating "a" [at [m] "b"; at [succ k] "up"], true)]);
     ("b", layer ~targets:[m] "b" [(stating "b" [at [p] "c"], true)]);
     ("c", layer ~targets:[p] "c" [(stating "c" [at [p] "d"], true)]);
     ("up", layer ~targets:[succ k] "up" [(stating "up" [], true)])]
  in
  let fact =
    mk_and (atom "r") (mk_and (atom "a") (mk_and (atom "b") (atom "c")))
  in
  check_chain "descent through a replacement"
    ("Full_fact " ^ string_of_coqterm fact
     ^ " layers=r,a,b,c eqs=e1 cut=- offered=a,b,c")
    (chain ~local_eqs layers root);
  check_chain "no descent through a replacement as written"
    ("Full_fact " ^ string_of_coqterm (mk_and (atom "r") (atom "a"))
     ^ " layers=r,a eqs=e1 cut=- offered=a")
    (chain layers root)

(* A layer is decided and measured with the conjuncts of the layers above
   it on its path among its stated formulas, witnesses included: a
   conjunct that one of them states is left out of it, the size and the
   clauses measured are those of the fact built, and a layer all of whose
   conjuncts are stated says nothing, attaches nothing and is not
   descended into. *)
let () =
  let g y = App (c "g", Var y) in
  let states ?witness conjuncts entries =
    { alt_links =
        (match witness with Some y -> [Witness y] | None -> [])
        @ List.map (fun t -> Conjunct t) conjuncts;
      alt_equations = []; alt_recursive = entries }
  in
  let root =
    layer "r" [(states ~witness:"y" [atom "r"; g "y"] [down "a"; down "s"],
                true)]
  in
  let layers =
    [("a", layer "a" [(states [g "y"; atom "a"] [down "b"], true)]);
     ("b", layer "b" [(states [atom "r"; atom "b"] [], true)]);
     ("s", layer "s" [(states [g "y"; atom "r"] [down "deep"], true)]);
     ("deep", layer "deep" [(states [atom "deep"] [], true)])]
  in
  let fact =
    mk_exists "y" type_any
      (mk_and (atom "r") (mk_and (g "y") (mk_and (atom "a") (atom "b"))))
  in
  let expected cut =
    "Full_fact " ^ string_of_coqterm fact ^ " layers=r,a,b eqs= cut="
    ^ cut ^ " offered=a,s,b"
  in
  check_chain "conjuncts stated above" (expected "-") (chain layers root);
  check_chain "conjuncts stated above: the size at the bound" (expected "-")
    (chain ~limits:{ unbounded with ll_size = size fact } layers root);
  let clauses =
    match clause_estimate Positive fact with
    | Some (clauses, _) -> clauses
    | None -> 0
  in
  check_chain "conjuncts stated above: the clauses at the bound"
    (expected "-")
    (chain ~limits:{ unbounded with ll_clauses = Some clauses } layers root);
  check_chain "conjuncts stated above: the size over the bound"
    ("Full_fact "
     ^ string_of_coqterm
         (mk_exists "y" type_any
            (mk_and (atom "r") (mk_and (g "y") (atom "a"))))
     ^ " layers=r,a eqs= cut=size offered=a,s,b")
    (chain ~limits:{ unbounded with ll_size = size fact - 1 } layers root)

(* Instances of a tuple of targets: a substitution for the variables of the
   general tuple makes the specific one; a repeated variable binds once; a
   variable of the specific tuple is no pattern to substitute, and the
   variables of the two tuples are apart whatever their names. *)
let () =
  check_bool "instance: a variable at a constructor" true
    (instance_targets [PVar "n"] [succ (PVar "k")]);
  check_bool "instance: a constructor at a variable" false
    (instance_targets [succ (PVar "k")] [PVar "n"]);
  check_bool "instance: a repeated variable at two equal patterns" true
    (instance_targets [PVar "x"; PVar "x"] [succ (PVar "y"); succ (PVar "y")]);
  check_bool "instance: a repeated variable at two different patterns" false
    (instance_targets [PVar "x"; PVar "x"] [succ (PVar "y"); zero]);
  check_bool "instance: a name in both tuples" true
    (instance_targets [PVar "x"; PVar "y"] [succ (PVar "y"); zero]);
  check_bool "instance: a name in both tuples, bound inside the other" true
    (instance_targets [succ (PVar "x"); PVar "y"]
       [succ (succ (PVar "y")); PVar "x"]);
  check_bool "instance: a name in both tuples, repeated in the specific one"
    false
    (instance_targets [PVar "x"; PVar "x"] [PVar "y"; PVar "x"]);
  check_bool "instance: tuples of different lengths" false
    (instance_targets [PVar "x"] [PVar "x"; PVar "y"])

let () =
  if !failures > 0 then
    begin
      Printf.eprintf "%d index matcher check(s) failed\n" !failures;
      exit 1
    end
  else
    print_endline "index matcher checks passed"
