#!/usr/bin/env python3
"""Tests of compare-inversions.py and inversions.py on hand-made problems."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import subprocess
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parents[1] / "tools"
SCRIPT = TOOLS / "compare-inversions.py"
sys.path.insert(0, str(TOOLS))

import inversions  # noqa: E402

LIST = "cStdlib_2eLists_2eList_2elist"
NAT = "cCorelib_2eInit_2eDatatypes_2enat___24t"


def inverse(name: str, formula: str) -> str:
    return f"fof('$_inversion_{name}', axiom, {formula}).\n"


def forall_list(variables: tuple[str, str], guards: list[str], numbers: tuple[int, int] = (7, 31)) -> str:
    """The inverse of list with the outer guards GUARDS, its variables named
    VARIABLES and its lifted symbols numbered NUMBERS."""
    a, l = variables
    lam, case = numbers
    body = (f"(p({LIST}___24a2({a},{l})) => (({l} = cnil) | "
            f"(happ(c_24__lam__{lam},{l}) = c_24__case__Stdlib_2eLists_2eList_2elist_24{case}___24a1({a}))))")
    for guard in reversed(guards):
        body = f"({guard} => {body})"
    return f"![{a},{l}]:{body}"


# The guarded inverse and its two guards.
SORT = "cType___24t(VA__1)"
DATA = f"{LIST}___24t(VA__1,VL__2)"
OTHER = inverse("Stdlib.Init.nat", f"![VX__3]:({NAT}(VX__3) => (VX__3 = cO))")
GOAL = "fof('_HAMMER_GOAL', conjecture, $true).\n"


def problem(*records: str) -> str:
    return "fof('$_def_x', axiom, $true).\n" + "".join(records) + GOAL


class NormalFormTest(unittest.TestCase):
    def test_variables_and_lifted_numbers_are_renamed_by_first_occurrence(self):
        left = forall_list(("VA__1", "VL__2"), [SORT], (7, 31))
        right = forall_list(("VA__90", "VL__91"), [SORT.replace("VA__1", "VA__90")], (12, 5))
        self.assertEqual(inversions.normal_form(left), inversions.normal_form(right))
        self.assertIn("$_lam_#1", inversions.normal_form(left))
        self.assertIn("$_case_Stdlib.Lists.List.list$#2_$a1", inversions.normal_form(left))

    def test_renaming_is_one_to_one(self):
        # One lifted symbol used twice is not two symbols.
        once = "(happ(c_24__lam__4,X1) = happ(c_24__lam__4,X1))"
        twice = "(happ(c_24__lam__4,X1) = happ(c_24__lam__5,X1))"
        self.assertNotEqual(inversions.normal_form(once), inversions.normal_form(twice))
        self.assertNotEqual(inversions.normal_form("(X1 = X1)"), inversions.normal_form("(X1 = X2)"))

    def test_digits_of_a_name_are_not_numbers(self):
        # The inductive of a case symbol is a name, and so is any other constant.
        self.assertNotEqual(inversions.normal_form("p(c_24__case__Foo2_247)"),
                            inversions.normal_form("p(c_24__case__Foo3_247)"))
        self.assertNotEqual(inversions.normal_form("p(cFoo2)"), inversions.normal_form("p(cFoo3)"))
        self.assertEqual(inversions.normal_form("p(c_24__case__Foo2_247)"),
                         inversions.normal_form("p(c_24__case__Foo2_2412)"))

    def assert_forms(self, equal: bool, left: str, right: str) -> None:
        compare = self.assertEqual if equal else self.assertNotEqual
        compare(inversions.normal_form(left), inversions.normal_form(right), (left, right))

    def test_the_binder_of_a_let_is_a_name(self):
        # $_let_<binder>_N: the binder 3_x1 is the Rocq name x1 at depth 3.
        self.assert_forms(True, "p(c_24__let__3__x1__40)", "p(c_24__let__3__x1__41)")
        self.assert_forms(False, "p(c_24__let__3__x1__40)", "p(c_24__let__3__x2__40)")
        self.assert_forms(False, "p(c_24__let__4__l__12680)", "p(c_24__let__5__l__12680)")
        # A binder renamed by refresh_varname, var_<binder>_N, holds a minted number.
        self.assert_forms(True, "p(c_24__let__var__v__CANONICAL__5__9919__10037)",
                          "p(c_24__let__var__v__CANONICAL__5__20__30)")
        self.assert_forms(False, "p(c_24__let__var__v__CANONICAL__5__9919__10037)",
                          "p(c_24__let__var__v__CANONICAL__6__9919__10037)")
        self.assertEqual(inversions.normal_form("p(c_24__let__var__var__15__QQ_27__27805__27823__30840___24a8)"),
                         "p($_let_var_var_15_QQ'_#1_#2_#3_$a8)")

    def test_the_index_of_a_canonical_binder_is_not_a_minted_number(self):
        # As in the inverse of CPermutation: $_fix_N_<binder>, N minted, the
        # binder v_CANONICAL_2.
        fix = "(c_24__fix__{}__v__CANONICAL__2___24a4(VX,VY) = happ(c_24__lam__{},VX))"
        self.assert_forms(True, fix.format(93, 2), fix.format(40, 41))
        self.assertEqual(inversions.normal_form(fix.format(93, 2)),
                         "($_fix_#1_v_CANONICAL_2_$a4(V1,V2) = happ($_lam_#2,V1))")
        self.assert_forms(False, fix.format(93, 2), fix.format(93, 93))
        self.assert_forms(False, fix.format(93, 2), fix.format(93, 2).replace("CANONICAL__2", "CANONICAL__3"))

    def test_the_other_minted_forms(self):
        self.assert_forms(True, "p(c_24__type__Foo_2ebar2__12)", "p(c_24__type__Foo_2ebar2__13)")
        self.assert_forms(False, "p(c_24__type__Foo_2ebar2__12)", "p(c_24__type__Foo_2ebar3__12)")
        self.assert_forms(True, "c_24__member__7___24a1(VX)", "c_24__member__8___24a1(VX)")
        self.assert_forms(True, "p(cunsupported____3)", "p(cunsupported____4)")
        # Two lifted types at one position compare equal, whatever they stand for.
        self.assert_forms(True, "c_24__type__5___24t(VX)", "c_24__type__9___24t(VX)")
        # The writer's suffix is kept: a type predicate is not a predicate.
        self.assert_forms(False, "c_24__type__5___24t(VX)", "c_24__type__5___24a1(VX)")
        # A constant of another form keeps its digits: $_arrow and $_ctor_bit_<ind>$<k>.
        self.assert_forms(False, "c_24__ctor__bit__Foo_241(VX)", "c_24__ctor__bit__Foo_242(VX)")

    def test_a_name_given_twice_is_the_sequence_of_its_records(self):
        first, second = inverse("I", "p(c_24__lam__1)"), inverse("I", "q(c_24__lam__2)")

        def compare(left: str, right: str) -> list[inversions.Difference]:
            return inversions.compare(inversions.inversion_axioms(left), inversions.inversion_axioms(right)).differences

        self.assertEqual(compare(problem(first, second), problem(first, second)), [])
        for other in (problem(second, first), problem(inverse("I", "r(c_24__lam__1)"), second), problem(first)):
            differences = compare(problem(first, second), other)
            self.assertEqual([difference.name for difference in differences], ["$_inversion_I"])
        self.assertEqual(differences[0].left, ("p($_lam_#1)", "q($_lam_#1)"))
        self.assertEqual(differences[0].right, ("p($_lam_#1)",))


def compare(left: Path, right: Path, *options: str
            ) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPT), *options, str(left), str(right)],
        capture_output=True, text=True)


class FilesTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="compare-inversions-")
        self.root = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write(self, name: str, text: str) -> Path:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path


class CompareTest(FilesTest):
    def test_equal_up_to_numbering(self):
        left = self.write("left.p", problem(inverse("Stdlib.Lists.List.list", forall_list(("VA__1", "VL__2"), [])),
                                            OTHER))
        right = self.write("right.p", problem(
            inverse("Stdlib.Lists.List.list", forall_list(("VA__40", "VL__41"), [], (3, 2))),
            OTHER.replace("VX__3", "VX__77")))
        result = compare(left, right)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout, "compared 1 problems, 2 inversion axioms: 0 differences\n")

    def test_a_guard_left_in_and_a_wrong_guard_removed(self):
        plugin = self.write("plugin.p", problem(inverse("Stdlib.Lists.List.list",
                                                        forall_list(("VA__1", "VL__2"), [SORT])), OTHER))
        for guards in ([SORT, DATA], [DATA]):
            script = self.write("script.p", problem(inverse("Stdlib.Lists.List.list",
                                                            forall_list(("VA__1", "VL__2"), guards)), OTHER))
            result = compare(script, plugin)
            self.assertEqual(result.returncode, 1, guards)
            lines = result.stdout.splitlines()
            self.assertEqual(lines[0], f"{script} {plugin}: $_inversion_Stdlib.Lists.List.list differs")
            self.assertIn("cType___24t(V1)", lines[2])
            self.assertEqual(lines[-1], "compared 1 problems, 2 inversion axioms: 1 differences")

    def test_an_axiom_one_side_lacks(self):
        left = self.write("left.p", problem(OTHER))
        right = self.write("right.p", problem())
        result = compare(left, right)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout.splitlines()[2], "  right: absent")

    def test_trees_compare_file_by_file(self):
        same = problem(OTHER)
        self.write("a/knn-32/g.p", same)
        self.write("b/knn-32/g.p", same.replace("VX__3", "VX__9"))
        self.write("a/knn-128/g.p", same)
        self.write("a/knn-128/g.prov", "not a problem")
        result = compare(self.root / "a", self.root / "b")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, f"knn-128/g.p: only under {self.root / 'a'}\n"
                                        "compared 2 problems, 1 inversion axioms: 1 differences\n")
        self.write("b/knn-128/g.p", same)
        self.assertEqual(compare(self.root / "a", self.root / "b").returncode, 0)

    def test_a_line_that_begins_as_an_inverse_and_is_not_one_record(self):
        right = self.write("right.p", problem(OTHER))
        for broken in ("fof('$_inversion_Stdlib.Init.nat', axiom, ![VX__3]:(\n(VX__3 = cO))).\n",
                       OTHER.replace(").\n", ").  \n"),
                       OTHER.replace("axiom", "conjecture")):
            left = self.write("left.p", problem(broken))
            result = compare(left, right)
            self.assertEqual((result.returncode, result.stdout), (2, ""), broken)
            self.assertIn(f"{left}: line 2 is not a one-line inversion axiom", result.stderr)

    def test_usage_errors(self):
        left = self.write("left.p", problem())
        result = compare(left, self.root)
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("are not two problem files or two directories", result.stderr)
        for name in ("a/knn-32", "b"):
            (self.root / name).mkdir(parents=True)
        self.write("a/knn-32/g.prov", "not a problem")
        result = compare(self.root / "a", self.root / "b")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("hold no problem file *.p", result.stderr)
        (self.root / "bad.p").write_bytes(b"\xff\n")
        result = compare(self.root / "bad.p", left)
        self.assertEqual((result.returncode, result.stdout), (2, ""))


# A whole problem as the writer lays it out, with its minted numbers as fields
# to fill: two arrow unfoldings over fresh variables, an inverse with its
# subject X<n> and a refreshed binder, a lambda, a case, a link equation, a
# lifted type, the writer's definitions of an arity and of a type predicate,
# the goal.
WHOLE = "\n".join((
    "fof('$_arrow_{arrow}', axiom, ![Vvar__{fresh}]:(c_24__arrow___24t("
    "cType,cProp,Vvar__{fresh}) => cProp___24t(Vvar__{fresh}))).",
    "fof('$_arrow_{other}', axiom, ![Vvar__{second}]:(c_24__arrow___24t("
    "cProp,cProp,Vvar__{second}) => cProp___24t(Vvar__{second}))).",
    f"fof('$_inversion_Stdlib.Lists.List.list', axiom, "
    f"![Vvar__0__A__{{binder}},VX{{subject}}]:({LIST}___24t("
    "Vvar__0__A__{binder},VX{subject}) => (VX{subject} = "
    "happ(c_24__lam__{lam},Vvar__0__A__{binder})))).",
    "fof('$_lam_{lam}$term', axiom, (c_24__lam__{lam} = "
    "c_24__case__Stdlib_2eLists_2eList_2elist_24{case})).",
    "fof('$_link_{link}', axiom, (c_24__type__{type} = cType)).",
    "fof('$_type_{type}', axiom, ![V0__A]:(c_24__type__{type}___24t(V0__A) "
    "=> cType___24t(V0__A))).",
    "fof('$adef_$_lam_{lam}_$a1', axiom, ![V_24X1]:"
    "(c_24__lam__{lam}___24a1(V_24X1) = happ(c_24__lam__{lam},V_24X1))).",
    "fof('$tdef_$_type_{type}', axiom, ![V_24X1]:"
    "(c_24__type__{type}___24t(V_24X1) <=> t(V_24X1,c_24__type__{type}))).",
    "fof('_HAMMER_GOAL', conjecture, p(c_24__lam__{lam})).",
    ""))
NUMBERS = dict(arrow=150, fresh=151, other=41, second=42, binder=7,
               subject=8, lam=12, case=13, link=40, type=9)
# The same problem with its numbers renamed one to one: its two arrow
# unfoldings sort the other way.
RENAMED = dict(arrow=3, fresh=900, other=20, second=21, binder=55,
               subject=6, lam=1000, case=2, link=31, type=4)


class RenumberedTest(unittest.TestCase):
    def test_the_numbers_of_record_names(self):
        for name, numbers in (
                ("$_type_1291", ["1291"]), ("$tdef_$_type_1291", ["1291"]),
                ("$adef_$_prop_98_$a3", ["98"]), ("$_lam_5$term", ["5"]),
                ("$_case_Corelib.Init.Datatypes.bool$77$true", ["77"]),
                ("$adef_$_case_Corelib.Init.Datatypes.bool$77_$a2", ["77"]),
                ("$_link_40", ["40"]), ("$_arrow_1036", ["1036"]),
                ("$adef_$_fix_12_v_CANONICAL_2_$a4", ["12"]),
                ("$_def_$_let_var_var_v_CANONICAL_2_10_11_12$x0",
                 ["10", "11", "12"]),
                ("$_def_$_let_1_$Anonymous_13$x0", ["13"]),
                ("$adef_$_let_1_$Anonymous_13_$a2", ["13"]),
                ("$adef_unsupported__3_$a1", ["3"]),
                ("$_def_Corelib.Init.Hexadecimal.uint_beq$D0$D1", []),
                ("$_inj_Corelib.Init.Decimal.D1", []),
                ("Stdlib.Lists.List.nth_error_nil2", [])):
            spans = inversions.name_numbers(name)
            self.assertEqual([name[start:end] for start, end in spans],
                             numbers, name)

    def test_the_numbers_of_variables(self):
        for token, name, numbers in (
                ("VX467", "X467", ["467"]),
                ("Vvar__1037", "var_1037", ["1037"]),
                ("Vvar__0__A__466", "var_0_A_466", ["466"]),
                ("Vvar__1___24Anonymous__13", "var_1_$Anonymous_13", ["13"]),
                ("Vvar__var__v__CANONICAL__5__99__100",
                 "var_var_v_CANONICAL_5_99_100", ["99", "100"]),
                ("V0__A", "0_A", []), ("Vv__CANONICAL__0", "v_CANONICAL_0", []),
                ("V_24X1", "$X1", []), ("V_24Y", "$Y", [])):
            self.assertEqual(inversions.variable_name(token), name)
            spans = inversions.variable_numbers(name)
            self.assertEqual([name[start:end] for start, end in spans],
                             numbers, token)

    def test_the_numbers_of_tokens(self):
        # A number is the run of digits of the token that spells it, read
        # through the escapes.
        for token, numbers in (
                ("c_24__case__Foo_247___24a1", ["7"]),
                ("c_24__let__var__2__x__5__6", ["5", "6"]),
                ("Vvar__1___24Anonymous__13", ["13"]),
                ("'$_case_Foo$12$x'", ["12"]), ("cFoo_247", [])):
            self.assertEqual([token[start:end] for start, end
                              in inversions.token_numbers(token)],
                             numbers, token)

    def test_one_renaming_for_the_whole_problem(self):
        lines = [line for _, line in
                 inversions.renumbered(WHOLE.format(**NUMBERS))]
        self.assertEqual(lines, [line for _, line in inversions.renumbered(
            WHOLE.format(**RENAMED))])
        # The lifted type is #10 in its record name, its link and its
        # definition alike.
        forms = list(map(str, lines))
        self.assertIn("fof('$_link_#9', axiom, (c_24__type__#10 = cType)).",
                      forms)
        self.assertIn("fof('$tdef_$_type_#10', axiom, ![V_24X1]:"
                      "(c_24__type__#10___24t(V_24X1) <=> "
                      "t(V_24X1,c_24__type__#10))).", forms)


class WholeFileTest(FilesTest):
    def whole_file(self, left: str, right: str
                   ) -> subprocess.CompletedProcess:
        return compare(self.write("left.p", left),
                       self.write("right.p", right), "--whole-file")

    def assert_differs(self, left: str, right: str, header: str) -> list[str]:
        """The two lines that follow HEADER in the answer on LEFT and
        RIGHT."""
        result = self.whole_file(left, right)
        lines = result.stdout.splitlines()
        self.assertEqual((result.returncode, lines[0]),
                         (1, f"{self.root / 'left.p'} {self.root / 'right.p'}"
                             f": {header}"), result.stdout + result.stderr)
        return lines[1:]

    def test_identical(self):
        result = self.whole_file(WHOLE.format(**NUMBERS),
                                 WHOLE.format(**NUMBERS))
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, "identical\n", ""))

    def test_identical_up_to_numbering(self):
        renamed = WHOLE.format(**RENAMED)
        # The writer sorts the records by name, so by their numbers.
        records = renamed.split("\n")
        resorted = "\n".join(sorted(records[:6]) + records[6:])
        self.assertNotEqual(resorted, renamed)
        for right in (renamed, resorted):
            result = self.whole_file(WHOLE.format(**NUMBERS), right)
            self.assertEqual(
                (result.returncode, result.stdout, result.stderr),
                (3, "identical up to numbering\n", ""))

    def test_records_alike_in_shape_are_told_apart_by_their_uses(self):
        # Two lifted types whose records differ in their numbers alone, the
        # goal naming one of them; sorted by name, the renaming swaps them.
        alike = "\n".join((
            "fof('$_type_{}', axiom, ![V0__A]:(c_24__type__{}___24t(V0__A) "
            "=> cType___24t(V0__A))).",
        ) * 2 + ("fof('_HAMMER_GOAL', conjecture, p(c_24__type__{})).", ""))
        result = self.whole_file(alike.format(12, 12, 30, 30, 12),
                                 alike.format(12, 12, 30, 30, 30))
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (3, "identical up to numbering\n", ""))

    def test_a_record_differs(self):
        guarded = WHOLE.format(**NUMBERS).replace(
            "=> (VX8 =", f"=> ({NAT}(VX8) & VX8 =")
        self.assertEqual(self.assert_differs(
            WHOLE.format(**NUMBERS), guarded, "a record differs"), [
                "  left:  line 3: fof('$_inversion_Stdlib.Lists.List.list', "
                "axiom, ![Vvar__0__A__#5,VX#6]:(" f"{LIST}___24t("
                "Vvar__0__A__#5,VX#6) => (VX#6 = happ(c_24__lam__#7,"
                "Vvar__0__A__#5)))).",
                "  right: line 3: fof('$_inversion_Stdlib.Lists.List.list', "
                "axiom, ![Vvar__0__A__#5,VX#6]:(" f"{LIST}___24t("
                f"Vvar__0__A__#5,VX#6) => ({NAT}(VX#6) & VX#6 = happ("
                "c_24__lam__#7,Vvar__0__A__#5)))).",
            ])
        # A side that has run out of lines: the goal is the last of either.
        records = WHOLE.format(**NUMBERS).split("\n")
        _, right = self.assert_differs(
            WHOLE.format(**NUMBERS), "\n".join(records[:-2] + records[-1:]),
            "a record differs")
        self.assertEqual(right, "  right: absent")

    def test_a_renaming_that_is_not_one_to_one_differs(self):
        renamed = WHOLE.format(**RENAMED)
        # The lifted type's record name renamed apart from its symbol.
        split = renamed.replace("'$_type_4'", "'$_type_5'")
        # The lambda and the case renamed to one number.
        merged = WHOLE.format(**{**RENAMED, "case": RENAMED["lam"]})
        # The goal's lambda renamed apart from the lambda of every other
        # record: each record alone is renamed one to one.
        apart = renamed.replace("p(c_24__lam__1000)", "p(c_24__lam__77)")
        self.assertNotEqual(apart, renamed)
        for right in (split, merged, apart):
            self.assert_differs(WHOLE.format(**NUMBERS), right,
                                "a record differs")

    def test_digits_that_are_not_minted_are_kept(self):
        original = WHOLE.format(**NUMBERS)
        for left, right in (("V0__A", "V1__A"), ("cProp", "cProp2"),
                            ("V_24X1", "V_24X2"),
                            ("$_inversion_Stdlib.Lists.List.list",
                             "$_inversion_Stdlib.Lists.List2.list")):
            self.assertIn(left, original)
            self.assert_differs(original, original.replace(left, right),
                                "a record differs")

    def test_the_same_records_in_another_order(self):
        records = WHOLE.format(**NUMBERS).split("\n")
        records[3], records[4] = records[4], records[3]
        left, right = self.assert_differs(
            WHOLE.format(**NUMBERS), "\n".join(records),
            "the order of the records differs")
        self.assertTrue(left.startswith("  left:  line 4: fof('$_lam_12$term'"))
        self.assertTrue(right.startswith("  right: line 4: fof('$_link_40'"))
        self.assertEqual(self.assert_differs(
            WHOLE.format(**NUMBERS),
            WHOLE.format(**NUMBERS).replace("\n", "\r\n"),
            "the line terminators differ"), [])

    def test_text_never_stands_for_a_number(self):
        # Neither a text that spells #1 nor a minted constant spelled with
        # other escapes is the number 5 renamed.
        for left, right in (
                ("p(c_24__lam__5)", "p($_lam_#1)"),
                ("p(c_24__lam__5)", "p(c_24__lam__#1)"),
                ("p(c_24__lam__5)", "p(c_24_5flam__5)"),
                ("p(c_24__lam__5)", "p(c_24__lam___35)")):
            self.assert_differs(f"fof('a', axiom, {left}).\n",
                                f"fof('a', axiom, {right}).\n",
                                "a record differs")
        self.assert_differs("fof('$_case_ind$5$x', axiom, p).\n",
                            "fof('$_case_ind$#1$x', axiom, p).\n",
                            "a record differs")

    def test_only_records_named_by_a_number_move(self):
        # A record whose name holds no minted number keeps its place among
        # the others: the writer sorts the records by name.
        self.assertEqual(self.assert_differs(
            "fof('a', axiom, p(c_24__lam__5)).\nfof('b', axiom, q).\n",
            "fof('b', axiom, q).\nfof('a', axiom, p(c_24__lam__6)).\n",
            "the order of the records differs"), [
                "  left:  line 1: fof('a', axiom, p(c_24__lam__#1)).",
                "  right: line 1: fof('b', axiom, q)."])
        # A record whose name holds one moves with its number.
        result = self.whole_file(
            "fof('$_lam_5$term', axiom, p(c_24__lam__5)).\n"
            "fof('$_lam_6$term', axiom, q(c_24__lam__6)).\n"
            "fof('a', axiom, r(c_24__lam__5)).\n",
            "fof('$_lam_3$term', axiom, q(c_24__lam__3)).\n"
            "fof('$_lam_7$term', axiom, p(c_24__lam__7)).\n"
            "fof('a', axiom, r(c_24__lam__7)).\n")
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (3, "identical up to numbering\n", ""))

    def test_terminators_differ_whatever_the_numbers(self):
        self.assertEqual(self.assert_differs(
            "fof('a', axiom, p(c_24__lam__5)).\n",
            "fof('a', axiom, p(c_24__lam__6)).\r\n",
            "the line terminators differ"), [])

    def assert_up_to_numbering(self, left: list[str], right: list[str]
                               ) -> None:
        result = self.whole_file("\n".join(left), "\n".join(right))
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (3, "identical up to numbering\n", ""))

    def test_a_position_alone_tells_two_numbers_apart(self):
        # 5 and 6 occur alike but for their positions in the record a.
        record = ("fof('$_lam_{0}$term', axiom, p(c_24__lam__{0})).",
                  "fof('a', axiom, r(c_24__lam__{0},c_24__lam__{1})).")
        self.assert_up_to_numbering(
            [record[0].format(5), record[0].format(6),
             record[1].format(5, 6)],
            [record[0].format(8), record[0].format(9),
             record[1].format(9, 8)])

    def test_records_sharing_numbers_in_either_order(self):
        # The records of 1 and 2 share both numbers; sorted by name, they
        # stand in opposite orders in the two files.
        records = ("fof('$_lam_{0}$term', axiom, s(c_24__lam__{1},"
                   "c_24__lam__{0})).",
                   "fof('$_lam_{1}$term', axiom, s(c_24__lam__{0},"
                   "c_24__lam__{0})).")
        self.assert_up_to_numbering(
            [record.format(1, 2) for record in records],
            [record.format(13, 12) for record in records[::-1]])

    def test_records_of_one_form_sorted_renamed(self):
        # The definitions of 1 and 2 stand in either order, after the
        # records that number them.
        records = ("fof('$_lam_{0}$term', axiom, u(c_24__lam__{0})).",
                   "fof('$adef_$_lam_{0}_$a1', axiom, v(c_24__lam__{0})).")
        self.assert_up_to_numbering(
            [records[0].format(1), records[0].format(2),
             records[1].format(2), records[1].format(1)],
            [records[0].format(11), records[0].format(12),
             records[1].format(11), records[1].format(12)])

    def test_usage_errors(self):
        left = self.write("left.p", WHOLE.format(**NUMBERS))
        result = compare(left, self.root, "--whole-file")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn(f"RIGHT {self.root} is not a problem file",
                      result.stderr)
        (self.root / "bad.p").write_bytes(b"\xff\n")
        result = compare(self.root / "bad.p", left, "--whole-file")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("not UTF-8", result.stderr)


if __name__ == "__main__":
    unittest.main()
