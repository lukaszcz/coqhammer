#!/usr/bin/env python3
"""Tests of summarize-kinds.py and kinds_summary.py on hand-made result trees
of the paired runner, built by the Tree of test_summarize_paired.py."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import subprocess
import tempfile
import unittest
from pathlib import Path

TESTS = Path(__file__).resolve().parent
TOOLS = TESTS.parent / "tools"
SCRIPT = TOOLS / "summarize-kinds.py"
sys.path.insert(0, str(TOOLS))
sys.path.insert(0, str(TESTS))

import kinds_summary as kinds  # noqa: E402
import paired_layout as layout  # noqa: E402
import paired_summary as summary  # noqa: E402
from paired_layout import Arm  # noqa: E402
from test_summarize_paired import Tree  # noqa: E402

ALL_ROUNDS = (1, 2, 3)
INVERSE = "$_inversion_Stdlib.Lists.List.list"
UNGUARDED = "![VA__1,VL__2]:(p(cStdlib_2eLists_2eList_2elist___24a2(VA__1,VL__2)) => (VL__2 = cnil))"
GUARDED = f"![VA__1,VL__2]:(cType___24t(VA__1) => {UNGUARDED[len('![VA__1,VL__2]:'):]})"
GOALS = ["g_tyvar", "g_tyvar_null", "g_data", "g_data_visible", "g_sort_cited", "g_sort_plain",
         "g_sort_same", "g_one_each", "g_same", "g_unread"]


def core_of(goal: str, *names: str) -> str:
    """An E core that cites NAMES."""
    records = "".join(f"fof(r{i}, axiom, $true, file('i/f/{goal}.p', '{name}')).\n" for i, name in enumerate(names))
    return f"% SZS output start CNFRefutation\n{records}% SZS output end CNFRefutation\n"


def problem_text(goal: str, inverse: str) -> str:
    return (f"fof('$_def_x', axiom, $true).\nfof('{INVERSE}', axiom, {inverse}).\n"
            f"fof('_HAMMER_GOAL', conjecture, p_{goal}).\n")


def kind_tree(root: Path, core: bool = False, arms=kinds.KIND_ARMS) -> Tree:
    """The arms by kind, and core when CORE, three rounds; every win at
    knn-32 by E, citing $_def_x unless said otherwise:
    g_tyvar         111 under sound, null, keep-tyvar and visible: follows tyvar
    g_tyvar_null    the same, null 101: on the side of keeping tyvar only
    g_data          111 under sound, null and keep-data: follows data
    g_data_visible  the same, and 111 under visible
    g_sort_cited    111 under all, cites the inverse, which keep-sort guards
    g_sort_plain    111 under all, its inverse guarded under keep-sort
    g_sort_same     111 under all, cites the inverse, stated alike under keep-sort
    g_one_each      sound round 1, core round 2
    g_same          sound and core round 2
    g_unread        111 under all; its core cannot be read
    and, with CORE, g_tyvar reconstructed by core in round 1."""
    names = [*arms, *(["core"] if core else [])]
    tree = Tree(root, GOALS, [Arm(name) for name in names])
    for goal in GOALS:
        tree.problem(goal, names, text=problem_text(goal, UNGUARDED))
    for goal in ("g_sort_cited", "g_sort_plain"):
        tree.problem(goal, ["keep-sort"], text=problem_text(goal, GUARDED))

    def win(arm: str, goal: str, rounds=ALL_ROUNDS, *cites: str) -> None:
        if arm in names:
            tree.win(arm, goal, rounds, core=core_of(goal, *(cites or ("$_def_x",))))

    for arm in ("sound", "null", "keep-tyvar", "visible"):
        win(arm, "g_tyvar")
        win(arm, "g_tyvar_null", (1, 3) if arm == "null" else ALL_ROUNDS)
    for arm in ("sound", "null", "keep-data"):
        win(arm, "g_data")
    for arm in ("sound", "null", "keep-data", "visible"):
        win(arm, "g_data_visible")
    win("all", "g_sort_cited", ALL_ROUNDS, "$_def_x", INVERSE)
    win("all", "g_sort_plain")
    win("all", "g_sort_same", ALL_ROUNDS, INVERSE)
    win("sound", "g_one_each", (1,))
    win("core", "g_one_each", (2,))
    win("sound", "g_same", (2,))
    win("core", "g_same", (2,))
    win("core", "g_tyvar", (1,))
    tree.win("all", "g_unread", ALL_ROUNDS)
    return tree


def summarize(*arguments) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(SCRIPT), *map(str, arguments)],
                          capture_output=True, text=True)


def section(text: str, title: str) -> str:
    """The lines of TEXT from the heading TITLE to the next heading of its
    level or above."""
    lines = text.splitlines()
    start = lines.index(title)
    level = title.split()[0]
    end = next((i for i in range(start + 1, len(lines))
                if lines[i].startswith("#") and len(lines[i].split()[0]) <= len(level)), len(lines))
    return "\n".join(lines[start:end])


class KindsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory(prefix="summarize-kinds-")
        cls.base = Path(cls.tmp.name)
        cls.plain = kind_tree(cls.base / "plain").build()
        cls.with_core = kind_tree(cls.base / "core", core=True).build()
        cls.run_plain = summary.read_run(cls.plain)
        cls.run_core = summary.read_run(cls.with_core)
        cls.output = summarize(cls.plain)
        assert cls.output.returncode == 0, cls.output.stderr

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def terms(self, run: summary.PairedRun, kind: str, cells=None) -> kinds.KindTerms:
        return kinds.kind_terms(run, kinds.patterns(run, cells), kinds.Attribution(run), kind, cells)

    def assert_refused(self, result: subprocess.CompletedProcess, message: str) -> None:
        self.assertEqual((result.returncode, result.stdout), (2, ""), result.stderr)
        self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)
        self.assertIn(message, result.stderr)

    def test_holding_and_lacking_arms(self):
        self.assertEqual(kinds.holding("tyvar"), ["sound", "null", "keep-tyvar", "visible"])
        self.assertEqual(kinds.holding("data"), ["sound", "null", "keep-data"])
        self.assertEqual(kinds.lacking(self.run_plain, "data"),
                         ["all", "keep-sort", "keep-product", "keep-tyvar", "keep-opaque", "keep-expanded",
                          "visible"])
        self.assertEqual(kinds.lacking(self.run_core, "tyvar"),
                         ["all", "core", "keep-sort", "keep-product", "keep-data", "keep-opaque",
                          "keep-expanded"])

    def test_a_goal_held_by_every_arm_with_the_guards_follows_the_kind(self):
        terms = self.terms(self.run_plain, "tyvar")
        self.assertEqual(terms.follows, ["g_tyvar"])
        self.assertNotIn("g_tyvar", terms.toward_following)
        for other in ("sort", "product", "data", "opaque", "expanded"):
            self.assertNotIn("g_tyvar", self.terms(self.run_plain, other).follows, other)

    def test_a_round_missing_under_null_leaves_the_side_of_keeping_only(self):
        terms = self.terms(self.run_plain, "tyvar")
        self.assertEqual(terms.kept, ["g_tyvar", "g_tyvar_null"])
        self.assertNotIn("g_tyvar_null", terms.follows)
        self.assertEqual(terms.toward_following, ["g_tyvar_null"])
        row = next(line for line in section(self.output.stdout, "## Over all cells").splitlines()
                   if line.startswith("| `tyvar` | `g_tyvar_null` |"))
        # The rounds of every arm: sound, null, all, visible, the six keep-K.
        self.assertEqual(row, "| `tyvar` | `g_tyvar_null` | kept, toward following | no | 111 | 101 | 000 | 111 "
                              "| 000 | 000 | 111 | 000 | 000 | 000 |")

    def test_visible_lacks_the_data_guards(self):
        terms = self.terms(self.run_plain, "data")
        self.assertEqual(terms.kept, ["g_data", "g_data_visible"])
        self.assertEqual(terms.follows, ["g_data"])

    def test_core_reconstructing_a_follower_once(self):
        self.assertEqual(self.terms(self.run_core, "tyvar").follows, [])
        self.assertEqual(self.terms(self.run_core, "data").follows, ["g_data"])

    def test_gains_are_attributed_by_the_inverses_they_cite(self):
        terms = self.terms(self.run_plain, "sort")
        self.assertEqual(terms.gained, ["g_sort_cited", "g_sort_plain", "g_sort_same", "g_unread"])
        self.assertEqual(terms.gained_attributed, ["g_sort_cited"])
        # For another kind the two arms state the inverse alike.
        self.assertEqual(self.terms(self.run_plain, "product").gained_attributed, [])
        by_kind = section(section(self.output.stdout, "## Over all cells"), "### By kind")
        self.assertIn("| `sort` | 4 | 1 | 0 | 0 | 0 | 0 | 0 |", by_kind)
        self.assertIn("| `tyvar` | 4 | 0 | 2 | 0 | 1 | 1 | 0 |", by_kind)

    def test_an_unreadable_core_cites_nothing_and_is_listed(self):
        unreadable = section(self.output.stdout, "## Unreadable cores")
        self.assertIn("| all 1 knn-32 eprover g_unread | incomplete core: no single start and end of its "
                      "output |", unreadable)

    def test_intermittent_toward_a_gain(self):
        tree = kind_tree(self.base / "toward-gain")
        tree.win("all", "g_same", (1, 3), core=core_of("g_same", "$_def_x"))
        tree.win("keep-product", "g_same", (1, 2), core=core_of("g_same", "$_def_x"))
        run = summary.read_run(tree.build())
        terms = self.terms(run, "sort")
        self.assertEqual(terms.toward_gain, ["g_same"])
        self.assertNotIn("g_same", terms.gained)
        # Under keep-product it is reconstructed in a majority of the rounds.
        self.assertEqual(self.terms(run, "product").toward_gain, [])

    def test_a_majority_under_a_lacking_arm_is_not_toward_following(self):
        tree = kind_tree(self.base / "lacking-majority")
        tree.win("all", "g_tyvar_null", (1, 2), core=core_of("g_tyvar_null", "$_def_x"))
        terms = self.terms(summary.read_run(tree.build()), "tyvar")
        self.assertEqual((terms.kept, terms.toward_following), (["g_tyvar"], []))

    def test_a_goal_of_every_arm_is_counted_for_no_kind(self):
        tree = kind_tree(self.base / "everywhere")
        for arm in kinds.KIND_ARMS:
            tree.win(arm, "g_same", ALL_ROUNDS, core=core_of("g_same", "$_def_x"))
        run = summary.read_run(tree.build())
        for kind in kinds.KINDS:
            terms = self.terms(run, kind)
            self.assertFalse(any("g_same" in goals for goals in vars(terms).values()), kind)

    def test_per_premise_count(self):
        self.assertEqual(self.terms(self.run_plain, "tyvar", ["knn-128"]).kept, [])
        self.assertEqual(self.terms(self.run_plain, "tyvar", ["knn-32"]).follows, ["g_tyvar"])
        knn_128 = section(self.output.stdout, "## Premise count `knn-128`")
        self.assertIn("| `tyvar` | 0 | 0 | 0 | 0 | 0 | 0 | 0 |", knn_128)
        self.assertIn("No goal is counted.", knn_128)

    def test_gained_reads_keep_k_and_not_sound(self):
        tree = kind_tree(self.base / "gained-sound")
        for arm in ("all", "sound"):
            tree.win(arm, "g_same", ALL_ROUNDS, core=core_of("g_same", "$_def_x"))
        terms = self.terms(summary.read_run(tree.build()), "sort")
        self.assertIn("g_same", terms.gained)
        self.assertNotIn("g_same", terms.kept)

    def test_attribution_reads_the_outputs_of_the_cell_it_counts(self):
        # A goal counted at a premise count is attributed when an output of
        # that premise count that reconstructs it in the winning arm cites an
        # inversion axiom that the two arms' problems of the output's cell
        # state differently.
        tree = kind_tree(self.base / "attribution-cells")
        # g_same: under keep-sort its inverse is guarded at both cells; all
        # reconstructs it at knn-32 citing the inverse and at knn-128 citing
        # none.
        tree.problem("g_same", ["keep-sort"], text=problem_text("g_same", GUARDED))
        tree.win("all", "g_same", ALL_ROUNDS, core=core_of("g_same", INVERSE))
        tree.win("all", "g_same", ALL_ROUNDS, cell="knn-128", core=core_of("g_same", "$_def_x"))
        # g_one_each: the inverse is guarded at knn-128 only, and the output
        # that cites it is at knn-32.
        tree.problem("g_one_each", ["keep-sort"], cells=("knn-128",), text=problem_text("g_one_each", GUARDED))
        tree.win("all", "g_one_each", ALL_ROUNDS, core=core_of("g_one_each", INVERSE))
        run = summary.read_run(tree.build())
        over_all = self.terms(run, "sort")
        self.assertEqual([goal for goal in ("g_same", "g_one_each") if goal in over_all.gained],
                         ["g_same", "g_one_each"])
        self.assertIn("g_same", over_all.gained_attributed)
        self.assertNotIn("g_one_each", over_all.gained_attributed)
        at_128 = self.terms(run, "sort", ["knn-128"])
        self.assertIn("g_same", at_128.gained)
        self.assertNotIn("g_same", at_128.gained_attributed)

    def test_attribution_reads_every_round(self):
        tree = kind_tree(self.base / "attribution-rounds")
        tree.win("all", "g_sort_plain", (2,), core=core_of("g_sort_plain", INVERSE))
        terms = self.terms(summary.read_run(tree.build()), "sort")
        self.assertEqual(terms.gained_attributed, ["g_sort_cited", "g_sort_plain"])

    def test_an_output_without_a_pair_of_problems_attributes_nothing(self):
        # keep-sort has no problem of g_sort_cited at knn-32, the cell of the
        # output that cites the inverse.
        tree = kind_tree(self.base / "unpaired")
        del tree.problems[("keep-sort", "knn-32", "g_sort_cited")]
        out = tree.build()
        terms = self.terms(summary.read_run(out), "sort")
        self.assertIn("g_sort_cited", terms.gained)
        self.assertEqual(terms.gained_attributed, [])
        output = summarize(out)
        self.assertEqual(output.returncode, 0, output.stderr)
        unpaired = section(output.stdout, "## Outputs without a pair of problems")
        self.assertEqual([line for line in unpaired.splitlines() if line.startswith("| `")],
                         ["| `g_sort_cited` | all | keep-sort | knn-32 |"])
        self.assertNotIn("## Outputs without a pair of problems", self.output.stdout)

    def test_a_problem_that_is_not_in_the_form_the_plugin_writes_is_refused(self):
        tree = kind_tree(self.base / "wrapped")
        wrapped = problem_text("g_sort_cited", GUARDED).replace(" => ", " =>\n", 1)
        tree.problem("g_sort_cited", ["keep-sort"], text=wrapped)
        self.assert_refused(summarize(tree.build()), "g_sort_cited.p: line 2 is not a one-line inversion axiom")

    def test_toward_following_needs_a_minority_in_every_lacking_arm(self):
        tree = kind_tree(self.base / "lacking-keep")
        tree.win("keep-sort", "g_tyvar_null", (1, 2), core=core_of("g_tyvar_null", "$_def_x"))
        terms = self.terms(summary.read_run(tree.build()), "tyvar")
        self.assertIn("g_tyvar_null", terms.kept)
        self.assertEqual(terms.toward_following, [])

    def test_two_of_four_rounds_are_neither_a_majority_nor_a_minority(self):
        goals = ["g_follow_3", "g_follow_2", "g_gain_1", "g_gain_2"]
        tree = Tree(self.base / "four-rounds", goals, [Arm(name) for name in kinds.KIND_ARMS], rounds=4)
        for goal in goals:
            tree.problem(goal, text=problem_text(goal, UNGUARDED))

        def win(arm: str, goal: str, rounds) -> None:
            tree.win(arm, goal, rounds, core=core_of(goal, "$_def_x"))

        for arm in kinds.holding("tyvar"):
            win(arm, "g_follow_3", (1, 2, 3))
            win(arm, "g_follow_2", (1, 2))
        for goal, rounds in (("g_gain_1", (1,)), ("g_gain_2", (1, 2))):
            win("all", goal, (1, 2, 3))
            win("keep-sort", goal, rounds)
        run = summary.read_run(tree.build())
        self.assertEqual(self.terms(run, "tyvar").toward_following, ["g_follow_3"])
        self.assertEqual(self.terms(run, "sort").toward_gain, ["g_gain_1"])

    def test_null_against_sound(self):
        tree = kind_tree(self.base / "noise")
        tree.win("sound", "g_same", ALL_ROUNDS, core=core_of("g_same", "$_def_x"))
        output = summarize(tree.build())
        noise = section(section(output.stdout, "## Over all cells"), "### Null against sound")
        self.assertIn("in none under `sound`: 0 (none); the reverse: 1 (`g_same`).", noise)

    def test_differing_list(self):
        listed = self.base / "listed.txt"
        listed.write_text("# ./prepare-corpus.sh hand-made\n# names: every hook\n"
                          + "".join(f"{goal}\n" for goal in GOALS))
        out = self.base / "differing.txt"
        result = summarize("--differing", self.with_core, "--list", listed, "--out", out)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(out.read_text(), "# ./prepare-corpus.sh hand-made\ng_tyvar\ng_tyvar_null\ng_data\n"
                                          "g_data_visible\ng_one_each\n")
        self.assertEqual(result.stdout, f"5 goals of {listed} differ between sound and core: written to {out}\n")

    def test_no_differing_goal_writes_no_list(self):
        tree = Tree(self.base / "alike", ["g_a", "g_b"], [Arm("sound"), Arm("core")])
        for goal in ("g_a", "g_b"):
            tree.problem(goal, text=problem_text(goal, UNGUARDED))
            for arm in ("sound", "core"):
                tree.win(arm, goal, (2,), core=core_of(goal, "$_def_x"))
        out_dir = tree.build()
        listed = self.base / "alike.txt"
        listed.write_text("# ./prepare-corpus.sh hand-made\ng_a\ng_b\n")
        out = self.base / "alike-differing.txt"
        result = summarize("--differing", out_dir, "--list", listed, "--out", out)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, f"no goal of {listed} differs between sound and core: {out} is not written\n")
        self.assertFalse(out.exists())
        # A list already there is not taken for the result: it is refused and
        # left as it is.
        out.write_text("# ./prepare-corpus.sh hand-made\ng_a\n")
        self.assert_refused(summarize("--differing", out_dir, "--list", listed, "--out", out),
                            f"no goal of {listed} differs between sound and core, and {out} exists")
        self.assertEqual(out.read_text(), "# ./prepare-corpus.sh hand-made\ng_a\n")

    def test_missing_arms_and_incomplete_directories_are_refused(self):
        self.assert_refused(summarize("--differing", self.plain, "--list", self.plain / layout.LIST_COPY,
                                      "--out", self.base / "none.txt"), f"{self.plain} lacks the arms core")
        self.assertFalse((self.base / "none.txt").exists())
        partial = kind_tree(self.base / "partial", arms=[arm for arm in kinds.KIND_ARMS if arm != "keep-opaque"])
        self.assert_refused(summarize(partial.build()), "lacks the arms keep-opaque: its arms are sound null")
        incomplete = kind_tree(self.base / "incomplete").build()
        layout.output_path(incomplete, "keep-data", 2, "vampire", "knn-128", "g_data").unlink()
        self.assert_refused(summarize(incomplete), "is not complete")
        self.assert_refused(summarize(self.base), "not a result directory")
        stray = self.base / "stray.txt"
        stray.write_text("# ./prepare-corpus.sh hand-made\nx_not_listed\n")
        self.assert_refused(summarize("--differing", self.with_core, "--list", stray, "--out", self.base / "x.txt"),
                            "1 goals are not goals of")

    def test_options_go_together(self):
        result = summarize("--differing", self.with_core)
        self.assertEqual(result.returncode, 2)
        self.assertIn("--differing, --list and --out go together", result.stderr)

    def test_output_is_deterministic(self):
        self.assertEqual(summarize(self.plain).stdout, self.output.stdout)
        self.assertNotRegex(self.output.stdout, r"[ \t]+\n")


if __name__ == "__main__":
    unittest.main()
