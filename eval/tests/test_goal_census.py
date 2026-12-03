#!/usr/bin/env python3
"""goal-census.py on hand-made lists and census rows: the counts and the
populations per list and per group, the goals without a row, the rows with
errors and the rows of goals not listed, the rules, the local facts and the
blocks of the rows with the second set of fields, beside rows without it,
the collected TSV, the name a result directory is known by, and the
failures."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "goal-census.py"

FIELDS = ("goal", "families", "ctor_headed_families", "hyp_pred", "hyp_data",
          "hyp_pred_at_ctor", "hyp_data_at_ctor", "hyp_single_ctor", "compound_params",
          "expanded_in_term_position", "poly_pred_tyvar", "prop_as_type_param", "errors")
HEADER = "\t".join(FIELDS)
SPEC_FIELDS = ("family_covers", "local_facts", "mutual_blocks", "spec_errors")
SPEC_HEADER = "\t".join(FIELDS + SPEC_FIELDS)
MISSING = "## Listed goals without a row: not a proposition, or not reached\n\n" \
    "A goal gets no row when it is not a proposition, on which the hook reports " \
    "`Goal not a proposition.` in the log of the compilation and does nothing, or when " \
    "the hook did not run on it, because its file failed to compile or was not " \
    "compiled.\n\n"


def row(goal: str, families: str = "", ctor: str = "",
        spec: tuple[list[str], list[str], list[str], int] | None = None,
        **counts: int) -> str:
    """The row of GOAL, each count 0 unless COUNTS gives it, with the
    second set SPEC, its entries and its errors, when it is given."""
    fields = [goal, families, ctor] + [str(counts.get(name, 0))
                                       for name in FIELDS[3:]]
    return "\t".join(fields) + spec_fields(spec)


def spec_fields(spec: tuple[list[str], list[str], list[str], int] | None
                ) -> str:
    """The fields of the second set SPEC after a TAB, or nothing for
    none."""
    if spec is None:
        return ""
    covers, facts, blocks, errors = spec
    return "".join("\t" + field for field in
                   (",".join(covers), ",".join(facts), ",".join(blocks),
                    str(errors)))


def cover(name: str, leaves: int, survivors: str, emitted: int,
          omitted: str = "-", stops: str = "-", weaker: int = 0,
          solved: int = 0, differ: str = "no", sort: str = "prop",
          modes: tuple[int, int, int, int, int, int] = (0, 0, 0, 0, 0, 0)
          ) -> str:
    """The entry of the eligible family NAME; MODES are the rules emitted
    and their size, conservative and emitted, and the splits each refuses
    and the other admits."""
    keys = ("emitted1", "size1", "emitted0", "size0", "refused1", "refused0")
    return "|".join(
        [name, "eligible=yes", f"sort={sort}", f"leaves={leaves}",
         f"survivors={survivors}", f"emitted={emitted}", f"omitted={omitted}",
         f"stops={stops}", f"weaker={weaker}", f"solved={solved}",
         f"differ={differ}"]
        + [f"{key}={value}" for key, value in zip(keys, modes)])


def fact(name: str, record: str, reason: str = "") -> str:
    return (f"{name}|family=M.f|record={record}|reason={reason}"
            "|layers=-|equalities=-")


BLOCK = "M.f/M.g|components=3|with=2|without=1"


# The lists, with their goals.
LISTS = {
    "tuning-a": ["a1", "a1'", "a3", "a4"],
    "tuning-b": ["b1", "b2"],
    "heldout-c": ["c1"],
}

# The rows of each result directory, written in this order, which is
# neither the byte order of the goals nor that of their files (a1'.tsv
# comes before a1.tsv).  a4 has no row; a3 has errors; the row of B1 is of a
# goal no list names.  In tuning-a, N_pred is {a1}, N_data {a1'}, N_local
# {a1, a1', a3}; in tuning-b, N_pred and N_local are {b1}.
#
# The rows of a3 and c1 have the first set alone.  M.ev and M.vec are in
# two rows each, and only the first in the byte order of the goals counts
# in a list or a group: those of a1.  The cover of M.ev differs between
# the two charging modes, which a1 and b1 mention; the work on that of
# M.vec stopped at its root.  a1 gets rules of M.ev, a Prop-sorted family,
# and no local fact; a1' rules of M.vec, a data family, and a common local
# fact; b1 a rule and a full local fact; b2 has a family that is not
# eligible, a hypothesis not read and the block of b1.
ROWS = {
    "tuning-a": [
        row("a3", "M.one", "", hyp_single_ctor=1, errors=2),
        row("a1", "M.ev,M.vec", "M.ev", hyp_pred=2, hyp_pred_at_ctor=1, poly_pred_tyvar=1),
        row("a1'", "M.vec", "M.vec", hyp_data=1, hyp_data_at_ctor=1, compound_params=3),
        row("B1", "M.zzz", "M.zzz", hyp_pred=1, hyp_pred_at_ctor=1),
    ],
    "tuning-b": [
        row("b1", "M.ev", "M.ev", hyp_pred=1, hyp_pred_at_ctor=1, prop_as_type_param=1),
        row("b2", "N.other", "", expanded_in_term_position=4, hyp_data=1),
    ],
    "heldout-c": [
        row("c1", "H.fin", "H.fin", hyp_data=1, hyp_data_at_ctor=2),
    ],
}

# The second sets of the rows that have one, by goal.
SPECS = {
    "a1": ([cover("M.ev", 3, "1/0/1", 2, omitted="says nothing:1",
                  weaker=1, solved=2, differ="yes",
                  modes=(2, 30, 3, 42, 1, 0)),
            cover("M.vec", 0, "-", 0, stops="work:1", sort="data")],
           [fact("H", "none", "no simplification; no common conjunct"),
            fact("n", "none", "no index")], [], 0),
    "a1'": ([cover("M.vec", 5, "1/1/1/1/1", 2, omitted="says nothing:3",
                   sort="data", modes=(2, 16, 2, 16, 0, 0))],
            [fact("v", "common", "size")], [], 1),
    "B1": ([cover("M.zzz", 9, "-", 9)], [], [], 0),
    "b1": ([cover("M.ev", 2, "1/1", 1, omitted="recursion:1",
                  stops="size:1", weaker=1, solved=1,
                  modes=(1, 7, 1, 7, 0, 0))],
           [fact("h", "full")], [BLOCK], 0),
    "b2": (["N.other|eligible=no|reason=enum"], ["x|record=-"], [BLOCK], 1),
}


def full_row(line: str) -> str:
    """The row LINE of ROWS with its second set, if it has one."""
    return line + spec_fields(SPECS.get(line.split("\t")[0]))


class GoalCensusTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.frozen = self.root / "frozen"
        self.frozen.mkdir()
        for name, goals in LISTS.items():
            text = f"# ./prepare-corpus.sh {name}\n# a comment\n" + "".join(g + "\n" for g in goals)
            (self.frozen / f"{name}.txt").write_text(text)
        self.results = self.root / "results"
        for name, rows in ROWS.items():
            for line in rows:
                self.write_row(name, full_row(line))

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write_row(self, name: str, line: str, goal: str | None = None) -> Path:
        census = self.results / name / "census"
        census.mkdir(parents=True, exist_ok=True)
        fields = line.split("\t")
        path = census / f"{goal or fields[0]}.tsv"
        header = SPEC_HEADER if len(fields) > len(FIELDS) else HEADER
        path.write_text(f"{header}\n{line}\n")
        return path

    def run_tool(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-B", str(SCRIPT), *args],
                              capture_output=True, text=True, cwd=cwd)

    def aggregate(self, *names: str) -> str:
        return self.aggregate_dirs(*(str(self.results / name) for name in names))

    def aggregate_dirs(self, *dirs: str, cwd: Path | None = None) -> str:
        result = self.run_tool("--frozen", str(self.frozen), *dirs, cwd=cwd)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def failure(self, *args: str) -> str:
        result = self.run_tool(*args)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(result.stdout, "")
        self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)
        return result.stderr

    def table_row(self, text: str, label: str) -> list[str]:
        """The values of the row LABEL of a table of TEXT."""
        lines = [line for line in text.splitlines() if line.startswith(f"| {label} |")]
        self.assertEqual(len(lines), 1, label)
        return [value.strip() for value in lines[0].split("|")[2:-1]]

    def test_columns(self) -> None:
        text = self.aggregate("heldout-c", "tuning-b", "tuning-a")
        header = [line for line in text.splitlines() if line.startswith("| measure |")]
        columns = ("| measure | `tuning-a` | `tuning-b` | `heldout-c` | "
                   "`tuning-*` | `heldout-*` |")
        self.assertEqual(header, [columns] * 3)

    def test_counts(self) -> None:
        text = self.aggregate("tuning-a", "tuning-b", "heldout-c")
        expected = {
            "goals listed": ["4", "2", "1", "6", "1"],
            "goals with a row": ["3", "2", "1", "5", "1"],
            "distinct families": ["3", "2", "1", "4", "1"],
            "distinct ctor_headed_families": ["2", "1", "1", "2", "1"],
            "goals with hyp_pred > 0": ["1", "1", "0", "2", "0"],
            "goals with hyp_data > 0": ["1", "1", "1", "2", "1"],
            "goals with hyp_pred_at_ctor > 0": ["1", "1", "0", "2", "0"],
            "goals with hyp_data_at_ctor > 0": ["1", "0", "1", "1", "1"],
            "goals with hyp_single_ctor > 0": ["1", "0", "0", "1", "0"],
            "goals with compound_params > 0": ["1", "0", "0", "1", "0"],
            "goals with expanded_in_term_position > 0": ["0", "1", "0", "1", "0"],
            "goals with poly_pred_tyvar > 0": ["1", "0", "0", "1", "0"],
            "goals with prop_as_type_param > 0": ["0", "1", "0", "1", "0"],
            "goals with errors > 0": ["1", "0", "0", "1", "0"],
            "goals without a row": ["1", "0", "0", "1", "0"],
            "rows of goals not listed": ["1", "0", "0", "1", "0"],
        }
        for label, values in expected.items():
            self.assertEqual(self.table_row(text, label), values, label)

    def test_populations(self) -> None:
        text = self.aggregate("tuning-a", "tuning-b", "heldout-c")
        self.assertEqual(self.table_row(text, "N_pred (hyp_pred_at_ctor > 0)"),
                         ["1", "1", "0", "2", "0"])
        self.assertEqual(self.table_row(text, "N_data (hyp_data_at_ctor > 0)"),
                         ["1", "0", "1", "1", "1"])
        self.assertEqual(
            self.table_row(text, "N_local (hyp_pred_at_ctor + hyp_data_at_ctor + hyp_single_ctor > 0)"),
            ["3", "1", "1", "4", "1"])
        # Each population with its own kind: a1, in N_local, gets rules
        # and no local fact, and a1 no rule of a data family.
        expected = {
            "N_pred: with a rule of a Prop-sorted family":
                ["1", "1", "0", "2", "0"],
            "N_pred: without the second set": ["0", "0", "0", "0", "0"],
            "N_data: with a rule of a data family": ["1", "0", "0", "1", "0"],
            "N_data: without the second set": ["0", "0", "1", "0", "1"],
            "N_local: with a local fact": ["1", "1", "0", "2", "0"],
            "N_local: without the second set": ["1", "0", "1", "1", "1"],
            "goals with a rule or a local fact": ["2", "1", "0", "3", "0"],
        }
        for label, values in expected.items():
            self.assertEqual(self.table_row(text, label), values, label)

    def test_spec_measures(self) -> None:
        text = self.aggregate("tuning-a", "tuning-b", "heldout-c")
        expected = {
            "goals with the second set": ["2", "2", "0", "4", "0"],
            "goals with the first set alone": ["1", "0", "1", "1", "1"],
            "distinct families with a cover": ["2", "1", "0", "2", "0"],
            "families not eligible: enum": ["0", "1", "0", "1", "0"],
            "families with a leaf below the root": ["1", "1", "0", "1", "0"],
            "leaves below the root": ["3", "2", "0", "3", "0"],
            "survivors at those leaves": ["2", "2", "0", "2", "0"],
            "rules emitted": ["2", "1", "0", "2", "0"],
            "rules omitted: recursion": ["0", "1", "0", "0", "0"],
            "rules omitted: says nothing": ["1", "0", "0", "1", "0"],
            "leaves not split: size": ["0", "1", "0", "0", "0"],
            "leaves not split: work": ["1", "0", "0", "1", "0"],
            "rules emitted, conservative mode": ["2", "1", "0", "2", "0"],
            "their size, conservative mode": ["30", "7", "0", "30", "0"],
            "rules emitted, emitted mode": ["3", "1", "0", "3", "0"],
            "their size, emitted mode": ["42", "7", "0", "42", "0"],
            "splits refused conservative, admitted emitted":
                ["1", "0", "0", "1", "0"],
            "splits refused emitted, admitted conservative":
                ["0", "0", "0", "0", "0"],
            "families whose cover differs between the modes":
                ["1", "0", "0", "1", "0"],
            "goals with such a family": ["1", "0", "0", "2", "0"],
            # Per distinct family: M.ev counts once in the group, with the
            # fields of a1.
            "fields with a weaker guard, emitted rules":
                ["1", "1", "0", "1", "0"],
            "fields solved, emitted rules": ["2", "1", "0", "2", "0"],
            "hypotheses": ["3", "2", "0", "5", "0"],
            "hypotheses with a full local fact": ["0", "1", "0", "1", "0"],
            "hypotheses with a common local fact": ["1", "0", "0", "1", "0"],
            "hypotheses without a fact: no index": ["1", "0", "0", "1", "0"],
            "hypotheses without a fact: no simplification; no common "
            "conjunct": ["1", "0", "0", "1", "0"],
            "hypotheses not read": ["0", "1", "0", "1", "0"],
            "distinct mutual blocks": ["0", "1", "0", "1", "0"],
            "their components": ["0", "3", "0", "3", "0"],
            "their components with a constant": ["0", "2", "0", "2", "0"],
            "their components without a constant": ["0", "1", "0", "1", "0"],
            "goals with a mutual block": ["0", "2", "0", "2", "0"],
            "goals with spec_errors > 0": ["1", "1", "0", "2", "0"],
        }
        for label, values in expected.items():
            self.assertEqual(self.table_row(text, label), values, label)
        self.assertNotIn("unvisited", text)
        spec_errors = text.split("## Rows with errors in the second set\n\n")
        self.assertEqual(spec_errors[1].split("\n\n")[1],
                         "- `tuning-a`: `a1'` (1)\n- `tuning-b`: `b2` (1)\n")

    def test_goal_in_two_lists(self) -> None:
        # A goal in two lists of a group, with a different row in each,
        # counts once per list in the group, and the fields of a family
        # that both rows name are those of the list first in byte order.
        for name, goals in (("tuning-a", LISTS["tuning-a"] + ["d"]),
                            ("tuning-b", LISTS["tuning-b"] + ["d"])):
            (self.frozen / f"{name}.txt").write_text(
                f"# ./prepare-corpus.sh {name}\n"
                + "".join(g + "\n" for g in goals))
        self.write_row("tuning-a", row("d", "M.d", "M.d", hyp_pred_at_ctor=1,
                                       spec=([cover("M.d", 1, "1", 1)],
                                             [], [], 1)))
        self.write_row("tuning-b", row("d", "M.d", "M.d", hyp_pred_at_ctor=1,
                                       spec=([cover("M.d", 2, "1/1", 0)],
                                             [fact("h", "full")], [], 2)))
        text = self.aggregate("tuning-a", "tuning-b")
        expected = {
            "goals with the second set": ["3", "3", "6"],
            "N_pred (hyp_pred_at_ctor > 0)": ["2", "2", "4"],
            "N_pred: with a rule of a Prop-sorted family": ["2", "1", "3"],
            "goals with a rule or a local fact": ["3", "2", "5"],
            "leaves below the root": ["4", "4", "4"],
            "hypotheses with a full local fact": ["0", "2", "2"],
            "goals with spec_errors > 0": ["2", "2", "4"],
        }
        for label, values in expected.items():
            self.assertEqual(self.table_row(text, label), values, label)
        spec_errors = text.split("## Rows with errors in the second set\n\n")
        self.assertEqual(spec_errors[1].split("\n\n")[1],
                         "- `tuning-a`: `a1'` (1), `d` (1)\n"
                         "- `tuning-b`: `b2` (1), `d` (2)\n")

    def test_first_set_alone(self) -> None:
        # Rows without the second set are read, count in the first, and
        # are absent from the measures of the second, not zero there.
        text = self.aggregate("heldout-c")
        self.assertEqual(self.table_row(text, "goals with a row"), ["1", "1"])
        self.assertEqual(self.table_row(text, "goals with the second set"),
                         ["0", "0"])
        self.assertEqual(
            self.table_row(text, "goals with the first set alone"),
            ["1", "1"])
        self.assertIn("a row with the first set alone has none of them, "
                      "which are absent there, not zero", text)

    def test_missing_and_error_rows(self) -> None:
        text = self.aggregate("tuning-a", "tuning-b")
        missing = text.split(MISSING)[1].split("\n\n")[0]
        self.assertEqual(missing, "- `tuning-a`: `a4`")
        errors = text.split("## Rows with errors\n\n")[1].split("\n\n")[1]
        self.assertEqual(errors, "- `tuning-a`: `a3` (2)")
        self.assertNotIn("B1", text)

    def test_nothing_missing(self) -> None:
        text = self.aggregate("heldout-c")
        self.assertIn(MISSING + "None.\n", text)
        self.assertTrue(text.endswith("the row is counted.\n\nNone.\n"))
        self.assertNotIn("tuning-*", text)

    def test_deterministic(self) -> None:
        self.assertEqual(self.aggregate("tuning-a", "heldout-c"), self.aggregate("heldout-c", "tuning-a"))

    def test_collect(self) -> None:
        self.write_row("tuning-a", row("a3", "M.one", "", ([], [], [], 0),
                                       hyp_single_ctor=1, errors=2))
        result = self.run_tool("--collect", str(self.results / "tuning-a"))
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines[0], SPEC_HEADER)
        rows = {line.split("\t")[0]: full_row(line)
                for line in ROWS["tuning-a"]}
        self.assertEqual(lines[1:3], [rows[goal] for goal in ("B1", "a1")])
        self.assertEqual(lines[3], rows["a1'"])
        self.assertEqual(lines[4].split("\t")[:3], ["a3", "M.one", ""])
        self.assertEqual(lines[4].split("\t")[-4:], ["", "", "", "0"])
        result = self.run_tool("--collect", str(self.results / "heldout-c"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout,
                         f"{HEADER}\n{ROWS['heldout-c'][0]}\n")

    def test_collect_both_sets(self) -> None:
        # The refusal names the first goals of each kind, and how many more.
        tuning_a = str(self.results / "tuning-a")
        self.assertIn("rows with the second set of fields (B1, a1, a1') and "
                      "rows without it (a3)",
                      self.failure("--collect", tuning_a))
        for goal in ("a5", "a6"):
            self.write_row("tuning-a", row(goal, spec=([], [], [], 0)))
        self.assertIn("rows with the second set of fields (B1, a1, a1' and 2 "
                      "more) and rows without it (a3)",
                      self.failure("--collect", tuning_a))

    def test_reading_order(self) -> None:
        # The files are read in the byte order of their names, so the first
        # failure in that order is the one reported, whatever the order they
        # were written in.
        for goal in ("z", "m", "c0", "C"):
            self.write_row("heldout-c", row("q"), goal)
        self.assertIn(f"{self.results / 'heldout-c' / 'census' / 'C.tsv'}: the row of 'q'",
                      self.failure("--collect", str(self.results / "heldout-c")))

    def test_directory_name(self) -> None:
        # A result directory is known by the name it is given, made absolute
        # and not resolved: a symbolic link by its own name, ".", ".." and a
        # trailing slash by the name of the directory they lead to.
        expected = self.aggregate("heldout-c")
        stored = self.root / "stored"
        (self.results / "heldout-c").rename(stored)
        links = self.root / "links"
        links.mkdir()
        (links / "heldout-c").symlink_to(stored)
        self.assertEqual(self.aggregate_dirs(str(links / "heldout-c")), expected)
        self.assertEqual(self.aggregate_dirs(str(links / "heldout-c") + "/"), expected)
        self.assertIn("names no list", self.failure("--frozen", str(self.frozen), str(stored)))
        stored.rename(self.results / "heldout-c")
        self.assertEqual(self.aggregate_dirs(".", cwd=self.results / "heldout-c"), expected)
        self.assertEqual(self.aggregate_dirs("..", cwd=self.results / "heldout-c" / "census"),
                         expected)

    def test_failures(self) -> None:
        frozen = str(self.frozen)
        other = self.root / "elsewhere" / "tuning-z"
        other.mkdir(parents=True)
        self.assertIn("names no list", self.failure("--frozen", frozen, str(other)))
        self.assertIn("not a directory", self.failure("--frozen", frozen, str(self.root / "none")))
        twice = self.root / "again" / "tuning-a"
        twice.mkdir(parents=True)
        self.assertIn("a second result directory",
                      self.failure("--frozen", frozen, str(self.results / "tuning-a"), str(twice)))
        (self.frozen / "other.txt").write_text("# ./prepare-corpus.sh other\ng\n")
        (self.results / "other" / "census").mkdir(parents=True)
        self.assertIn("not named tuning-* or heldout-*",
                      self.failure("--frozen", frozen, str(self.results / "other")))
        (self.frozen / "pre-tuning-x.txt").write_text("# ./prepare-corpus.sh x\ng\n")
        (self.results / "pre-tuning-x" / "census").mkdir(parents=True)
        self.assertIn("not named tuning-* or heldout-*",
                      self.failure("--frozen", frozen, str(self.results / "pre-tuning-x")))
        (self.results / "tuning-b" / "census" / "b2.tsv").rename(
            self.results / "tuning-b" / "census" / "b3.tsv")
        self.assertIn("the row of 'b2'",
                      self.failure("--frozen", frozen, str(self.results / "tuning-b")))
        self.write_row("heldout-c", row("c1", hyp_pred=-1))
        self.assertIn("hyp_pred is '-1'", self.failure("--collect", str(self.results / "heldout-c")))
        (self.results / "heldout-c" / "census" / "c1.tsv").write_text(f"{HEADER}\n")
        self.assertIn("not the census header and one row",
                      self.failure("--collect", str(self.results / "heldout-c")))
        self.assertIn("no census directory", self.failure("--collect", str(twice)))
        heldout = str(self.results / "heldout-c")
        self.write_row("heldout-c",
                       row("c1", spec=(["M.x|leaves=1"], [], [], 0)))
        self.assertIn("family_covers entry 'M.x' has no eligible",
                      self.failure("--collect", heldout))
        self.write_row("heldout-c", row("c1", spec=(["M.x|leaves"], [], [], 0)))
        self.assertIn("family_covers has the entry 'M.x|leaves'",
                      self.failure("--collect", heldout))
        self.write_row("heldout-c",
                       row("c1", spec=([cover("M.x", -1, "-", 0)], [], [], 0)))
        self.assertIn("leaves of 'M.x' is '-1'",
                      self.failure("--collect", heldout))
        # The words of the entries.
        for entry, message in (
                ("M.x|eligible=maybe", "eligible of 'M.x' is 'maybe'"),
                (cover("M.x", 1, "1", 1, sort="type"),
                 "sort of 'M.x' is 'type'"),
                (cover("M.x", 1, "1", 1, differ="maybe"),
                 "differ of 'M.x' is 'maybe'"),
                (cover("M.x", 1, "1", 1).replace("|sort=prop", ""),
                 "family_covers entry 'M.x' has no sort"),
                (cover("M.x", 2, "1/x", 1), "survivors of 'M.x' is 'x'")):
            self.write_row("heldout-c", row("c1", spec=([entry], [], [], 0)))
            self.assertIn(message, self.failure("--collect", heldout))
        self.write_row("heldout-c",
                       row("c1", spec=([], [fact("h", "partial")], [], 0)))
        self.assertIn("record of 'h' is 'partial'; expected one of full, "
                      "common, none, -", self.failure("--collect", heldout))
        self.write_row("heldout-c", row("c1", spec=([], [], [], -1)))
        self.assertIn("spec_errors is '-1'", self.failure("--collect", heldout))
        self.write_row("heldout-c",
                       row("c1", spec=([cover("M.x", 1, "-", 0, stops="size")],
                                       [], [], 0)))
        self.assertIn("stops of 'M.x' is 'size'",
                      self.failure("--collect", heldout))
        (self.results / "heldout-c" / "census" / "c1.tsv").write_text(
            f"{SPEC_HEADER}\n{row('c1')}\n")
        self.assertIn("13 fields; expected 17",
                      self.failure("--collect", heldout))


if __name__ == "__main__":
    unittest.main()
