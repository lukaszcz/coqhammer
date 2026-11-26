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


def compare(left: Path, right: Path) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(SCRIPT), str(left), str(right)],
                          capture_output=True, text=True)


class CompareTest(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
