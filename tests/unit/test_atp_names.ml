(* Regression tests for the decoding of the premise names an ATP reports back.
   The names come from tptp_out, and recovering the Coq constant behind one is
   prefix and suffix surgery on hardcoded offsets, so a change to the emitted
   naming scheme silently mis-attributes premises rather than failing loudly.
   Checking it end-to-end would need the external provers installed; these cases
   pin the decoding itself, offline and per prover-independent, together with
   the reading of the SZS status lines that decide whether a reconstruction is
   attempted at all. *)

let failures = ref 0

let report label expected actual =
  incr failures;
  Printf.eprintf "FAIL %s: expected [%s], got [%s]\n" label expected actual

let check_strings label expected actual =
  if expected <> actual then
    report label (String.concat "; " expected) (String.concat "; " actual)

let check_pairs label expected actual =
  let show l = String.concat "; " (List.map (fun (x, y) -> x ^ "/" ^ y) l) in
  if expected <> actual then report label (show expected) (show actual)

let check_string label expected actual =
  if expected <> actual then report label expected actual

(* The names a split axiom set produces: a definition split over its conjuncts,
   a case axiom split over its constructors and its linking axiom, and a lifted
   lambda.  Only the constant each one belongs to may survive the decoding. *)
let split_axiom_names =
  [ "$_def_$_lam_1$Corelib.Init.Datatypes.O";
    "$_def_$_case_Corelib.Init.Datatypes.nat$2$O";
    "$_def_Corelib.Init.Nat.add$S";
    "$_case_Corelib.Init.Datatypes.nat$2$O";
    "$_case_Corelib.Init.Datatypes.nat$2$link";
    "$_case_$_case_Corelib.Init.Datatypes.nat$3$O";
    "$_typeof_extraction_deptypes.h$conj";
    "$_typeof_extraction_deptypes.h";
    "$_def_extraction_deptypes.h$conj" ]

let () =
  check_strings "defs"
    [ "Corelib.Init.Nat.add"; "extraction_deptypes.h" ]
    (Atp_names.get_defs split_axiom_names);
  check_strings "typings"
    [ "extraction_deptypes.h" ]
    (Atp_names.get_typings split_axiom_names);
  check_strings "cases"
    [ "Corelib.Init.Datatypes.nat" ]
    (Atp_names.get_cases split_axiom_names);
  (* A lifted lambda and a case axiom are not premises the user can be shown,
     so nothing in the set counts as a plain dependency. *)
  check_strings "deps" [] (Atp_names.get_deps split_axiom_names)

(* A case axiom may nest: the subject is the innermost name, whatever the depth. *)
let () =
  check_strings "nested cases"
    [ "Corelib.Init.Datatypes.nat" ]
    (Atp_names.get_cases [ "$_case_$_case_Corelib.Init.Datatypes.nat$3$O" ]);
  check_string "nested case subject" "Corelib.Init.Datatypes.nat"
    (Atp_names.case_name_subject
       "$_case_$_case_Corelib.Init.Datatypes.nat$3$O");
  (* A name carrying no subject must not be mistaken for one. *)
  check_string "subjectless case" "$none" (Atp_names.case_name_subject "$2$O")

(* A definition axiom that was not split keeps its name whole, and one that was
   loses only the suffix -- never a leading segment of the constant. *)
let () =
  check_string "unsplit name" "Foo.bar" (Atp_names.strip_dollar_suffix "Foo.bar");
  check_string "split name" "Foo.bar"
    (Atp_names.strip_dollar_suffix "Foo.bar$conj");
  check_strings "unsplit def" [ "Foo.bar" ]
    (Atp_names.get_defs [ "$_def_Foo.bar" ])

(* The constructor-derived axioms carry their own prefixes. *)
let () =
  check_strings "inversions" [ "Foo.tree" ]
    (Atp_names.get_inversions [ "$_inversion_Foo.tree"; "$_def_Foo.bar" ]);
  check_strings "injections" [ "Foo.N" ]
    (Atp_names.get_injections [ "$_inj_Foo.N"; "$_case_Foo.tree$2$L" ]);
  check_strings "constructor code owners" [ "Foo.tree"; "Δ.tree" ]
    (Atp_names.get_constructor_code_types
       [ "$_ctor_code_Foo.tree$Foo.N"; "$_ctor_bit_Foo.tree$0";
         "$_ctor_code_Δ.tree$Δ.node"; "$_def_Foo.bar" ]);
  check_strings "malformed constructor code names" []
    (Atp_names.get_constructor_code_types
       [ "$_ctor_code_"; "$_ctor_code_$Foo.N"; "$_ctor_code_Foo.tree";
         "$_ctor_code_Foo.tree$" ]);
  check_pairs "discrims" [ ("Foo.L", "Foo.N") ]
    (Atp_names.get_discrims [ "$_discrim_Foo.L$Foo.N"; "$_def_Foo.bar" ])

(* A pattern rule carries its leaf's ordinal after the family; both it and the
   generic inverse name one inversion hint. *)
let () =
  check_strings "pattern rule inversions" [ "Foo.vec" ]
    (Atp_names.get_inversions
       [ "$_inversion_Foo.vec"; "$_inversion_Foo.vec$3" ]);
  (* the name the translation gives the rule of the leaf S(S(k)) of the
     family ev of tests/plugin/spec_defs.v, which carries a dot of its own *)
  check_strings "pattern rule of a library family" [ "spec_defs.ev" ]
    (Atp_names.get_inversions [ "$_inversion_spec_defs.ev$3" ]);
  check_strings "pattern rule premises" [ "spec_defs.ev" ]
    (Atp_names.get_inversion_premises [ "$_inversion_spec_defs.ev$3" ])

let show_hinv h =
  String.concat "$" (h.Atp_names.hinv_owner :: h.hinv_ind :: h.hinv_eqs)

let check_hinvs label expected names =
  check_strings label expected (List.map show_hinv (Atp_names.get_hinvs names))

(* A local fact names the hypothesis it inverts, the family of its type and the
   local equalities matching used.  Hypothesis names are not filtered by their
   initial letter: a primed or Unicode-initial local is a valid owner. *)
let () =
  (match Atp_names.get_hinvs [ "$_hinv_h$Foo.vec" ] with
   | [ { Atp_names.hinv_owner = "h"; hinv_ind = "Foo.vec"; hinv_eqs = [] } ] ->
      ()
   | l -> report "local fact" "h$Foo.vec" (String.concat "; " (List.map show_hinv l)));
  (match Atp_names.get_hinvs [ "$_hinv_h$Foo.fam$e1$e2" ] with
   | [ { Atp_names.hinv_owner = "h"; hinv_ind = "Foo.fam";
         hinv_eqs = [ "e1"; "e2" ] } ] ->
      ()
   | l ->
      report "local fact equalities" "h$Foo.fam$e1$e2"
        (String.concat "; " (List.map show_hinv l)));
  check_hinvs "primed owner" [ "h'$Foo.vec" ] [ "$_hinv_h'$Foo.vec" ];
  check_hinvs "Unicode-initial owner" [ "δ$Foo.vec$ε" ] [ "$_hinv_δ$Foo.vec$ε" ];
  check_hinvs "malformed local facts" []
    [ "$_hinv_$Foo.vec"; "$_hinv_h$"; "$_hinv_h$Foo.vec$"; "$_hinv_h";
      "$_hinv_h$Foo.vec$$e" ]

(* [hinv_name] names a local fact as [get_hinvs] reads it back, on the
   names that tests/plugin/local_facts.v makes the translation emit: an
   owner with a prime or digits, and a family of a library or of a module
   of the fixture. *)
let () =
  List.iter
    (fun name ->
       match Atp_names.get_hinvs [ name ] with
       | [ h ] when Atp_names.hinv_name h = name -> ()
       | l -> report "hinv_name read back" name
                (String.concat "; " (List.map show_hinv l)))
    [ "$_hinv_h$spec_defs.fin"; "$_hinv_h'$spec_defs.fin";
      "$_hinv_x1$spec_defs.fin"; "$_hinv_v$spec_defs.vec";
      "$_hinv_m$local_facts.LfMod.lfam" ];
  check_strings "hinv_name"
    [ "$_hinv_h$spec_defs.fin"; "$_hinv_h$spec_defs.fin$e" ]
    [ Atp_names.hinv_name
        { Atp_names.hinv_owner = "h"; hinv_ind = "spec_defs.fin";
          hinv_eqs = [] };
      Atp_names.hinv_name
        { Atp_names.hinv_owner = "h"; hinv_ind = "spec_defs.fin";
          hinv_eqs = [ "e" ] } ]

(* The names of local facts with equalities: no two of the owners, families
   and equalities below, whose names hold primes and digits and are
   prefixes of one another, print the same name, and each name reads back
   as what it was printed from.  A Rocq identifier and a qualified name
   hold no '$', the separator of the segments, so the segments of a name
   are those it is printed from. *)
let () =
  let owners = [ "h"; "h'"; "h0"; "e"; "e0"; "e'0" ] in
  let families = [ "fin"; "M.fin"; "M.fin'" ] in
  let equalities =
    [ []; [ "e" ]; [ "e0" ]; [ "e'" ]; [ "e"; "e0" ]; [ "e"; "e'" ];
      [ "e0"; "e1"; "e10" ]; [ "h" ] ]
  in
  let facts =
    List.concat_map
      (fun owner ->
         List.concat_map
           (fun ind ->
              List.map
                (fun eqs ->
                   { Atp_names.hinv_owner = owner; hinv_ind = ind;
                     hinv_eqs = eqs })
                equalities)
           families)
      owners
  in
  let names = List.map Atp_names.hinv_name facts in
  check_string "names of local facts with equalities are distinct"
    (string_of_int (List.length facts))
    (string_of_int (List.length (List.sort_uniq compare names)));
  List.iter2
    (fun h name ->
       match Atp_names.get_hinvs [ name ] with
       | [ h' ] when h' = h -> ()
       | l -> report "hinv_name with equalities read back" name
                (String.concat "; " (List.map show_hinv l)))
    facts names

(* The owners of a core: bare premises, the subjects of typings and
   definitions, and the hypotheses and equalities of local facts.  The goal,
   internal names and inverses own nothing. *)
let mixed_core =
  [ "Foo.lemma"; "$_typeof_x"; "$_def_d$1"; "$_hinv_h$Foo.fam$e1$e2";
    "_HAMMER_GOAL"; "$_inversion_Foo.vec"; "$_inversion_Foo.fam$2" ]

let () =
  check_strings "owners" [ "Foo.lemma"; "d"; "e1"; "e2"; "h"; "x" ]
    (Atp_names.get_owners mixed_core);
  check_strings "mixed inversions" [ "Foo.fam"; "Foo.vec" ]
    (Atp_names.get_inversions mixed_core);
  check_strings "reserved names own nothing" []
    (Atp_names.get_owners
       [ "_HAMMER_GOAL"; "HAMMER_GOAL"; "_HAMMER_bogus"; "$anonymous";
         "$_def_$_lam_1$Corelib.Init.Datatypes.O"; "$_typeof_" ]);
  check_strings "primed and Unicode-initial owners" [ "h'"; "δ"; "ε" ]
    (Atp_names.get_owners [ "δ"; "$_typeof_h'"; "$_typeof_ε$conj" ]);
  (* A qualified global stays whole: it must never retain a local [h]. *)
  check_strings "qualified global typing" [ "Top.M.h" ]
    (Atp_names.get_owners [ "$_typeof_Top.M.h" ])

(* The names whose type the core states, the owners a directed inversion can
   act on: bare premises and the subjects of typings, not the subjects of
   definitions nor the hypotheses and equalities of local facts. *)
let () =
  check_strings "typed names" [ "Foo.lemma"; "x" ]
    (Atp_names.get_typed_names mixed_core);
  check_strings "primed and Unicode-initial typed names" [ "h'"; "δ"; "ε" ]
    (Atp_names.get_typed_names [ "δ"; "$_typeof_h'"; "$_typeof_ε$conj" ])

(* An applied typing axiom alone, without the membership of its constant,
   still names the constant as an owner, a typing and a typed name. *)
let () =
  let applied_only = [ "$_typeof_Foo.f$applied"; "$_typeof_x$applied" ] in
  check_strings "applied typing owners" [ "Foo.f"; "x" ]
    (Atp_names.get_owners applied_only);
  check_strings "applied typings" [ "Foo.f"; "x" ]
    (Atp_names.get_typings applied_only);
  check_strings "applied typed names" [ "Foo.f"; "x" ]
    (Atp_names.get_typed_names applied_only)

(* A membership bridge, the unfolding of the membership in a type, belongs
   to no declaration: like a lifted symbol it names nothing, and the theory
   it was built with travels with the declarations that mention the type. *)
let () =
  let bridge = [ "$_member_12" ] in
  check_strings "bridge deps" [] (Atp_names.get_deps bridge);
  check_strings "bridge owners" [] (Atp_names.get_owners bridge);
  check_strings "bridge typings" [] (Atp_names.get_typings bridge);
  check_strings "bridge typed names" [] (Atp_names.get_typed_names bridge);
  check_strings "bridge definitions" [] (Atp_names.get_defs bridge);
  check_strings "bridge inversions" [] (Atp_names.get_inversions bridge);
  check_strings "bridge beside a premise" [ "Foo.lemma" ]
    (Atp_names.get_owners ("Foo.lemma" :: bridge))

(* A family named only by a local fact is a hint, not a premise to keep: the
   fact travels with its hypothesis. *)
let () =
  let hinv_only = [ "$_hinv_h$Foo.vec" ] in
  check_strings "local fact hint" [ "Foo.vec" ]
    (Atp_names.get_inversions hinv_only);
  check_strings "local fact premises" []
    (Atp_names.get_inversion_premises hinv_only);
  check_strings "pattern rule premises" [ "Foo.vec" ]
    (Atp_names.get_inversion_premises ("$_inversion_Foo.vec$3" :: hinv_only))

(* One rule for a family, whichever name carries it: a Unicode-initial family
   is kept and a reserved one is dropped. *)
let () =
  let inverse = [ "$_inversion_Δ.tree" ] in
  let both = "$_hinv_h$Δ.tree" :: inverse in
  check_strings "Unicode-initial inversion" [ "Δ.tree" ]
    (Atp_names.get_inversions inverse);
  check_strings "Unicode-initial inversion premise" [ "Δ.tree" ]
    (Atp_names.get_inversion_premises inverse);
  check_strings "Unicode-initial hint from both sources" [ "Δ.tree" ]
    (Atp_names.get_inversions both);
  check_strings "Unicode-initial premise from both sources" [ "Δ.tree" ]
    (Atp_names.get_inversion_premises both);
  let reserved = [ "$_inversion_$_lam_1"; "$_inversion__HAMMER_x" ] in
  check_strings "reserved inversions" [] (Atp_names.get_inversions reserved);
  check_strings "reserved inversion premises" []
    (Atp_names.get_inversion_premises reserved)

(* A local fact hints its family first and then the other families of its
   mutual block, in the order of the block; each family once, at its first
   place.  The family of an inverse alone adds no other, and without local
   facts the hints are unchanged. *)
let () =
  let block = function
    | "M.evn" | "M.odd" -> [ "M.evn"; "M.odd" ]
    | "M.ta" | "M.tb" | "M.tc" -> [ "M.ta"; "M.tb"; "M.tc" ]
    | ind -> [ ind ]
  in
  let hints names =
    Atp_names.inversion_hints ~block (Atp_names.get_hinvs names)
      (Atp_names.get_inversions names)
  in
  check_strings "local fact of a mutual family" [ "M.evn"; "M.odd" ]
    (hints [ "$_hinv_h$M.evn" ]);
  check_strings "local fact of the second family" [ "M.odd"; "M.evn" ]
    (hints [ "$_hinv_h$M.odd" ]);
  check_strings "local fact of three families" [ "M.tb"; "M.ta"; "M.tc" ]
    (hints [ "$_hinv_h$M.tb$e" ]);
  check_strings "a sibling hinted before" [ "M.evn"; "M.odd"; "M.x" ]
    (hints [ "$_hinv_h$M.odd"; "$_inversion_M.evn"; "$_inversion_M.x" ]);
  check_strings "two local facts" [ "M.evn"; "M.odd"; "M.ta"; "M.tb"; "M.tc" ]
    (hints [ "$_hinv_g$M.ta"; "$_hinv_h$M.evn" ]);
  check_strings "inverse of a mutual family" [ "M.evn" ]
    (hints [ "$_inversion_M.evn" ]);
  check_strings "no local fact" [ "M.a"; "M.b" ]
    (Atp_names.inversion_hints ~block [] [ "M.a"; "M.b" ])

(* A local fact's hypothesis and equalities own its axiom whatever their
   initial letter; a malformed local fact gives neither an owner nor a hint. *)
let () =
  check_strings "primed local fact owner" [ "h'" ]
    (Atp_names.get_owners [ "$_hinv_h'$Foo.vec" ]);
  check_strings "Unicode-initial local fact owners" [ "δ"; "ε" ]
    (Atp_names.get_owners [ "$_hinv_δ$Foo.vec$ε" ]);
  let malformed = [ "$_hinv_$Foo.vec"; "$_hinv_h$"; "$_hinv_h$Foo.vec$" ] in
  check_strings "malformed local fact owners" []
    (Atp_names.get_owners malformed);
  check_strings "malformed local fact hints" []
    (Atp_names.get_inversions malformed)

(* Internal names the translation invents are not premises to report. *)
let () =
  check_strings "internal names dropped" []
    (Atp_names.get_defs [ "$_def__HAMMER_bogus"; "$_def_$anonymous" ]);
  check_strings "duplicates collapsed" [ "Foo.bar" ]
    (Atp_names.get_defs [ "$_def_Foo.bar$conj"; "$_def_Foo.bar$S" ])

let show_status = function
  | None -> "none"
  | Some s -> Atp_names.string_of_szs_status s

let check_status label expected ln =
  let actual = Atp_names.szs_success_of_line ln in
  if expected <> actual then
    report (label ^ " (" ^ ln ^ ")") (show_status expected) (show_status actual)

(* The status lines of E 3.5.11, Vampire 5.0.1, CVC4 1.8 and z3_tptp 4.16, as
   each prints them when run with the plugin's command line on small TPTP
   problems: one whose conjecture follows from an axiom, one with
   contradictory axioms and an unrelated conjecture, one with a conjecture
   that does not follow, one without a conjecture whose axioms are
   contradictory, and two on which the provers do not finish.  CVC4 and
   z3_tptp answer Theorem for the contradictory axioms. *)
let () =
  let theorem = Some Atp_names.Theorem
  and contradictory = Some Atp_names.ContradictoryAxioms in
  check_status "E theorem" theorem "% SZS status Theorem";
  check_status "E contradictory" contradictory "% SZS status ContradictoryAxioms";
  check_status "Vampire theorem" theorem "% SZS status Theorem for thm";
  check_status "Vampire contradictory" contradictory
    "% SZS status ContradictoryAxioms for ca";
  check_status "CVC4 theorem" theorem "% SZS status Theorem for thm";
  check_status "z3_tptp theorem" theorem "% SZS status Theorem";
  check_status "Vampire timeout" None "% SZS status Timeout for grp";
  check_status "CVC4 gave up" None "% SZS status GaveUp for inf";
  check_status "z3_tptp gave up" None "% SZS status GaveUp";
  check_status "E countersatisfiable" None "% SZS status CounterSatisfiable";
  check_status "Vampire countersatisfiable" None
    "% SZS status CounterSatisfiable for csat";
  check_status "E unsatisfiable" None "% SZS status Unsatisfiable";
  check_status "CVC4 unsatisfiable" None "% SZS status Unsatisfiable for unsat";
  check_status "E proof start" None "% SZS output start CNFRefutation";
  check_status "E proof record" None
    "fof(c, conjecture, p, file('thm.p', c)).";
  check_status "z3_tptp core" None "% SZS core a c "

(* The prefix and the blanks around the words are optional, the tokens are
   exact, and the words must open the line. *)
let () =
  check_status "old E prefix" (Some Atp_names.Theorem) "# SZS status Theorem";
  check_status "no prefix, tab" (Some Atp_names.ContradictoryAxioms)
    "SZS status\tContradictoryAxioms";
  check_status "carriage return" (Some Atp_names.Theorem)
    "% SZS status Theorem\r";
  check_status "newline not a blank" None "% SZS status\nTheorem";
  check_status "longer theorem token" None "% SZS status TheoremX";
  check_status "longer contradictory token" None
    "% SZS status ContradictoryAxiomsX for ca";
  check_status "words elsewhere" None "% Proof found: SZS status Theorem";
  check_status "no status words" None "% Theorem";
  check_status "empty line" None ""

let () =
  if !failures > 0 then
    begin
      Printf.eprintf "%d ATP premise-name check(s) failed\n" !failures;
      exit 1
    end
  else
    print_endline "ATP premise-name checks passed"
