#!/usr/bin/env python3
"""goal-census.py on hand-made lists and census rows: the counts and the
populations per list and per group, the goals without a row, the rows with
errors and the rows of goals not listed, the collected TSV, the name a
result directory is known by, and the failures."""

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
MISSING = "## Listed goals without a row: not a proposition, or not reached\n\n" \
    "A goal gets no row when it is not a proposition, on which the hook reports " \
    "`Goal not a proposition.` in the log of the compilation and does nothing, or when " \
    "the hook did not run on it, because its file failed to compile or was not " \
    "compiled.\n\n"


def row(goal: str, families: str = "", ctor: str = "", **counts: int) -> str:
    """The row of GOAL, each count 0 unless COUNTS gives it."""
    return "\t".join([goal, families, ctor] + [str(counts.get(name, 0)) for name in FIELDS[3:]])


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
                self.write_row(name, line)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write_row(self, name: str, line: str, goal: str | None = None) -> Path:
        census = self.results / name / "census"
        census.mkdir(parents=True, exist_ok=True)
        path = census / f"{goal or line.split(chr(9))[0]}.tsv"
        path.write_text(f"{HEADER}\n{line}\n")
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
        self.assertEqual(header, ["| measure | `tuning-a` | `tuning-b` | `heldout-c` | `tuning-*` | `heldout-*` |"] * 2)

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

    def test_missing_and_error_rows(self) -> None:
        text = self.aggregate("tuning-a", "tuning-b")
        missing = text.split(MISSING)[1].split("\n\n")[0]
        self.assertEqual(missing, "- `tuning-a`: `a4`")
        errors = text.split("## Rows with errors\n\n")[1].split("\n\n")[1]
        self.assertEqual(errors, "- `tuning-a`: `a3` (2)\n")
        self.assertNotIn("B1", text)

    def test_nothing_missing(self) -> None:
        text = self.aggregate("heldout-c")
        self.assertIn(MISSING + "None.\n", text)
        self.assertTrue(text.endswith("the row is counted.\n\nNone.\n"))
        self.assertNotIn("tuning-*", text)

    def test_deterministic(self) -> None:
        self.assertEqual(self.aggregate("tuning-a", "heldout-c"), self.aggregate("heldout-c", "tuning-a"))

    def test_collect(self) -> None:
        result = self.run_tool("--collect", str(self.results / "tuning-a"))
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines[0], HEADER)
        rows = {line.split("\t")[0]: line for line in ROWS["tuning-a"]}
        self.assertEqual(lines[1:], [rows[goal] for goal in ("B1", "a1", "a1'", "a3")])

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


if __name__ == "__main__":
    unittest.main()
