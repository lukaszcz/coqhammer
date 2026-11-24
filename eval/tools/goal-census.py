#!/usr/bin/env python3
"""Aggregate the census rows of the evaluation hook over the frozen goal
lists, or collect the rows of one list.

A result directory is the directory a corpus was compiled in with the hook
in the mode census, which wrote there census/<goal>.tsv for every goal it
reached: the header line and the goal's row, TAB-separated.  eval/README.md
("The goal census") defines the fields.  The directory belongs to the list
whose file name, without .txt, is the directory's name as given on the
command line, made absolute without resolving symbolic links (so `.`, `..`
and a trailing slash name the directory they lead to, and a symbolic link
is known by its own name): the census of FROZEN/tuning-dependent-slice.txt
is in a directory named tuning-dependent-slice, such as the work directory
of `./prepare-corpus.sh dependent-slice --work-dir DIR/tuning-dependent-slice`.

With --frozen FROZEN RESULT_DIR..., the call prints Markdown: for every
list and for the groups of the lists named tuning-* and heldout-* among
them, the number of goals listed and of their rows, of the distinct
families and constructor-headed families of these rows, and of the goals
whose count of each field is above 0; then the populations N_pred, N_data
and N_local; and then the listed goals without a row and the rows with
errors, which are counted all the same.  A listed goal has no row when it is
not a proposition, on which the hook reports `Goal not a proposition.` in
the log of the compilation and does nothing, or when the hook did not run on
it, because its file failed to compile or was not compiled.  Only the rows of listed goals
count: a row of another goal is ignored, and the number of them is given.
In a group a goal is a goal of a list, and a family is known by its name.
The lists are in the byte order of their names, tuning-* first.

With --collect RESULT_DIR, the call prints the rows of the directory as one
TSV: the header line, then the rows in the byte order of the goals.

The call fails, printing why on one line of stderr, when a list cannot be
read, is not named tuning-* or heldout-*, or has two result directories;
when a result directory is not one or names no list of FROZEN; and when a
row file is not the header and one row of its own goal, with a count that
is a natural number.

Exit status: 0 on success, 2 on a failure or a usage error.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import os
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import paired_layout as layout  # noqa: E402
from paired_layout import LayoutError  # noqa: E402

LISTS = ("families", "ctor_headed_families")
COUNTS = ("hyp_pred", "hyp_data", "hyp_pred_at_ctor", "hyp_data_at_ctor", "hyp_single_ctor",
          "compound_params", "expanded_in_term_position", "poly_pred_tyvar",
          "prop_as_type_param", "errors")
HEADER = "\t".join(("goal",) + LISTS + COUNTS)
GROUPS = ("tuning-", "heldout-")
# The populations: a goal is in one when the sum of its fields is above 0.
POPULATIONS = (("N_pred", ("hyp_pred_at_ctor",)),
               ("N_data", ("hyp_data_at_ctor",)),
               ("N_local", ("hyp_pred_at_ctor", "hyp_data_at_ctor", "hyp_single_ctor")))


@dataclass
class Row:
    line: str
    goal: str
    lists: dict[str, list[str]]
    counts: dict[str, int]


def read_row(path: Path) -> Row:
    lines = layout.read_text(path).splitlines()
    if len(lines) != 2 or lines[0] != HEADER:
        raise LayoutError(f"{path}: not the census header and one row")
    fields = lines[1].split("\t")
    if len(fields) != len(HEADER.split("\t")):
        raise LayoutError(f"{path}: {len(fields)} fields; expected {len(HEADER.split(chr(9)))}")
    goal = fields[0]
    if goal != path.name.removesuffix(".tsv"):
        raise LayoutError(f"{path}: the row of {goal!r}")
    lists = {name: value.split(",") if value else []
             for name, value in zip(LISTS, fields[1:1 + len(LISTS)])}
    counts = {}
    for name, value in zip(COUNTS, fields[1 + len(LISTS):]):
        if not value.isascii() or not value.isdigit():
            raise LayoutError(f"{path}: {name} is {value!r}; expected a natural number")
        counts[name] = int(value)
    return Row(lines[1], goal, lists, counts)


def read_rows(directory: Path) -> dict[str, Row]:
    """The rows of DIRECTORY/census, by goal."""
    census = directory / "census"
    if not census.is_dir():
        raise LayoutError(f"{directory}: no census directory")
    return {row.goal: row for row in map(read_row, sorted(census.glob("*.tsv")))}


@dataclass
class Census:
    """The census of a list or a group: its goals, each with a list name,
    and the rows of the goals that have one."""
    goals: list[tuple[str, str]]
    rows: dict[tuple[str, str], Row]
    ignored: int

    def measures(self) -> list[tuple[str, int]]:
        rows = self.rows.values()
        measures = [("goals listed", len(self.goals)), ("goals with a row", len(self.rows))]
        for name in LISTS:
            measures.append((f"distinct {name}", len({f for row in rows for f in row.lists[name]})))
        for name in COUNTS:
            measures.append((f"goals with {name} > 0", sum(row.counts[name] > 0 for row in rows)))
        measures += [("goals without a row", len(self.goals) - len(self.rows)),
                     ("rows of goals not listed", self.ignored)]
        return measures

    def populations(self) -> list[tuple[str, int]]:
        return [(f"{name} ({' + '.join(fields)} > 0)",
                 sum(sum(row.counts[f] for f in fields) > 0 for row in self.rows.values()))
                for name, fields in POPULATIONS]


def list_census(name: str, goals: list[str], rows: dict[str, Row]) -> Census:
    listed = set(goals)
    return Census([(name, goal) for goal in goals],
                  {(name, goal): rows[goal] for goal in goals if goal in rows},
                  sum(goal not in listed for goal in rows))


def group_census(members: list[Census]) -> Census:
    return Census([goal for census in members for goal in census.goals],
                  {key: row for census in members for key, row in census.rows.items()},
                  sum(census.ignored for census in members))


def group_of(name: str) -> str:
    for group in GROUPS:
        if name.startswith(group):
            return group
    raise LayoutError(f"list {name}: not named {' or '.join(g + '*' for g in GROUPS)}")


def read_censuses(frozen: Path, dirs: list[str]) -> dict[str, Census]:
    """The census of every list with a result directory among DIRS, then of
    every group with a list among them, in the order of the columns."""
    by_list: dict[str, Path] = {}
    for spelled in dirs:
        directory = Path(spelled)
        if not directory.is_dir():
            raise LayoutError(f"{spelled}: not a directory")
        name = Path(os.path.abspath(spelled)).name
        if not (frozen / f"{name}.txt").is_file():
            raise LayoutError(f"{spelled}: names no list of {frozen} (no {name}.txt)")
        if name in by_list:
            raise LayoutError(f"{spelled}: a second result directory of the list {name}")
        group_of(name)
        by_list[name] = directory
    names = sorted(by_list, key=lambda name: (GROUPS.index(group_of(name)), name))
    censuses = {}
    for name in names:
        _, goals = layout.read_list(frozen / f"{name}.txt")
        censuses[name] = list_census(name, goals, read_rows(by_list[name]))
    for group in GROUPS:
        members = [censuses[name] for name in names if group_of(name) == group]
        if members:
            censuses[group + "*"] = group_census(members)
    return censuses


def table(columns: list[str], rows: list[tuple[str, list[int]]]) -> str:
    lines = ["| measure | " + " | ".join(f"`{c}`" for c in columns) + " |",
             "|:---|" + "---:|" * len(columns)]
    lines += [f"| {label} | " + " | ".join(map(str, values)) + " |" for label, values in rows]
    return "\n".join(lines)


def transposed(censuses: dict[str, Census], measures) -> list[tuple[str, list[int]]]:
    columns = [measures(census) for census in censuses.values()]
    return [(label, [column[i][1] for column in columns]) for i, (label, _) in enumerate(columns[0])]


def goal_lines(censuses: dict[str, Census], select) -> list[str]:
    lines = []
    for name, census in censuses.items():
        if name.endswith("*"):
            continue
        items = select(census)
        if items:
            lines.append(f"- `{name}`: " + ", ".join(items))
    return lines or ["None."]


def report(censuses: dict[str, Census]) -> str:
    columns = list(censuses)
    missing = goal_lines(censuses, lambda c: [f"`{key[1]}`" for key in c.goals
                                              if key not in c.rows])
    errors = goal_lines(censuses, lambda c: [f"`{goal}` ({row.counts['errors']})"
                                             for (_, goal), row in c.rows.items()
                                             if row.counts["errors"]])
    sections = [
        "# Goal census",
        "## Counts\n\n" + table(columns, transposed(censuses, Census.measures)),
        "## Populations\n\n" + table(columns, transposed(censuses, Census.populations)),
        "## Listed goals without a row: not a proposition, or not reached\n\n"
        "A goal gets no row when it is not a proposition, on which the hook reports "
        "`Goal not a proposition.` in the log of the compilation and does nothing, or when "
        "the hook did not run on it, because its file failed to compile or was not "
        "compiled.\n\n" + "\n".join(missing),
        "## Rows with errors\n\nThe goal and its errors; the row is counted.\n\n" + "\n".join(errors),
    ]
    return "\n\n".join(sections) + "\n"


def collect(directory: str) -> str:
    rows = read_rows(Path(directory))
    return "".join(line + "\n" for line in [HEADER] + [rows[goal].line for goal in sorted(rows)])


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="goal-census.py",
        description="Aggregate the census rows of the hook over the frozen lists (Markdown), "
                    "or collect the rows of one list (TSV).",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", metavar="FROZEN", help="the directory of the frozen lists")
    mode.add_argument("--collect", action="store_true", help="print the rows of one RESULT_DIR")
    parser.add_argument("dirs", metavar="RESULT_DIR", nargs="+",
                        help="a directory census/ is in; the last component of the path "
                             "given, made absolute without resolving symbolic links, names "
                             "its list")
    args = parser.parse_args(argv)
    if args.collect and len(args.dirs) != 1:
        parser.error("--collect takes one RESULT_DIR")
    return args


def main(argv: list[str]) -> int:
    args = parse_args(argv)
    try:
        if args.collect:
            text = collect(args.dirs[0])
        else:
            text = report(read_censuses(Path(args.frozen), args.dirs))
    except (LayoutError, OSError) as error:
        print(f"goal-census.py: {layout.describe(error)}", file=sys.stderr)
        return 2
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
