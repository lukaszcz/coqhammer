(* Regression tests for the names the translation generates and for the decoding
   of the premise names an ATP reports back.
   The names come from tptp_out, and recovering the Coq constant behind one is
   prefix and suffix surgery on hardcoded offsets, so a change to the emitted
   naming scheme silently mis-attributes premises rather than failing loudly.
   Checking it end-to-end would need the external provers installed; these cases
   pin the decoding itself, offline and per prover-independent. *)

let failures = ref 0

let report label expected actual =
  incr failures;
  Printf.eprintf "FAIL %s: expected [%s], got [%s]\n" label expected actual

let check_strings label expected actual =
  if expected <> actual then
    report label (String.concat "; " expected) (String.concat "; " actual)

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
  (* A name carrying no subject must not be mistaken for one. *)
  check_strings "subjectless case" [] (Atp_names.get_cases [ "$_case_$2$O" ])

(* A definition axiom that was not split keeps its name whole, and one that was
   loses only the suffix -- never a leading segment of the constant. *)
let () =
  check_strings "unsplit def" [ "Foo.bar" ]
    (Atp_names.get_defs [ "$_def_Foo.bar" ]);
  check_strings "split def" [ "Foo.bar" ]
    (Atp_names.get_defs [ "$_def_Foo.bar$conj" ])

(* The constructor-derived axioms carry their own prefixes. *)
let () =
  check_strings "inversions" [ "Foo.tree" ]
    (Atp_names.get_inversions [ "$_inversion_Foo.tree"; "$_def_Foo.bar" ])

(* Internal names the translation invents are not premises to report. *)
let () =
  check_strings "internal names dropped" []
    (Atp_names.get_defs [ "$_def__HAMMER_bogus"; "$_def_$anonymous" ]);
  check_strings "duplicates collapsed" [ "Foo.bar" ]
    (Atp_names.get_defs [ "$_def_Foo.bar$conj"; "$_def_Foo.bar$S" ])

(* A hypothesis and a qualified name may start with a Unicode letter. *)
let () =
  check_strings "unicode deps" [ "ε"; "Δ.lem" ]
    (Atp_names.get_deps [ "ε"; "Δ.lem"; "$_def_Δ.lem"; "HAMMER_GOAL" ])

(* The types are those of the constructor codes and the heads of the types
   of the subjects of the other constructor-derived axioms (of a
   discrimination, its first type), reserved or missing heads left out. *)
let () =
  let head = function
    | "Foo.N" -> Some "Foo.tree"
    | "Foo.L" -> Some "Foo.list"
    | "Foo.M" -> Some "Foo.other"
    | "Δ.t" -> Some "Δ.t"
    | "Bar.u" -> Some "Bar.k"
    | "Foo.Z" -> Some "$True"
    | "Foo.f" -> Some "Foo.wrong"
    | _ -> None
  in
  check_strings "types"
    [ "Bar.k"; "Foo.codes"; "Foo.list"; "Foo.tree"; "Δ.t" ]
    (Atp_names.get_types ~head
       [ "$_ctor_code_Foo.codes$Foo.C9"; "$_inj_Foo.N"; "$_discrim_Foo.L$Foo.M";
         "$_inversion_Δ.t$2"; "$_case_$_case_Bar.u$2$O"; "$_case_Foo.Z$1$link";
         "$_case_Baz.v$1$link"; "$_def_Foo.f" ])

(* What the builders make, the parsers take apart. *)
let () =
  let open Atp_names in
  let nat = "Corelib.Init.Datatypes.nat" in
  let case = case_name nat "2" in
  check_strings "built defs" [ "Foo.f"; "Foo.g" ]
    (get_defs
       [ def_name "Foo.f"; suffixed (def_name "Foo.g") "term";
         suffixed (def_name case) "O"; suffixed (def_name (lam_name "1")) "S" ]);
  check_strings "built typings" [ "Foo.f"; "Foo.g" ]
    (get_typings [ typeof_name "Foo.f"; suffixed (typeof_name "Foo.g") "applied" ]);
  check_strings "built cases" [ nat ]
    (get_cases [ suffixed case "link"; suffixed (case_name case "3") "O" ]);
  check_strings "built inversions" [ "Foo.list"; "Foo.tree" ]
    (get_inversion_premises
       [ inversion_name "Foo.tree"; suffixed (inversion_name "Foo.list") "2" ]);
  check_strings "built types"
    [ nat; "Foo.C"; "Foo.D"; "Foo.codes"; "Foo.tree" ]
    (get_types ~head:Option.some
       [ inj_name "Foo.C"; discrim_name "Foo.D" "Foo.E"; case;
         ctor_code_name "Foo.codes" "Foo.C9"; inversion_name "Foo.tree" ]);
  let hinv = { hinv_owner = "H"; hinv_ind = "Foo.le"; hinv_eqs = [ "e1"; "e2" ] } in
  check_strings "built local fact" [ hinv_name hinv ]
    (List.map hinv_name (get_hinvs [ hinv_name hinv; def_name "H" ]));
  check_strings "definition subjects" [ "Foo.f"; case ]
    (List.map drop_def_prefix [ def_name "Foo.f"; case ]);
  check_strings "defined lifts" [ lam_name "1"; lam_name "2"; type_name "3" ]
    (List.filter_map defined_lift_symbol
       [ lam_name "1"; suffixed (lam_name "2") "term"; type_name "3";
         lam_name ""; suffixed (lam_name "") "O"; case; def_name (lam_name "4") ]);
  let bit = ctor_bit_name nat "0" in
  check_strings "constructor bits" [ bit ]
    (List.filter is_ctor_bit_name [ bit; ctor_code_name nat "O"; nat ]);
  let generated =
    [ bit; case; tydef_name (type_name "1"); link_name "2"; arrow_name "3";
      fix_name "4" "f"; member_name "5"; prop_name "6"; cast_name "7";
      let_name "x" "8" ]
  in
  check_strings "generated names" generated
    (List.filter is_generated_name (nat :: "$HasType" :: "x" :: generated));
  check_strings "generated names are no dependencies" [] (get_deps generated)

let () =
  if !failures > 0 then
    begin
      Printf.eprintf "%d ATP premise-name check(s) failed\n" !failures;
      exit 1
    end
  else
    print_endline "ATP premise-name checks passed"
