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

A row may hold the second set of fields, which the census reads from the
translation with the pattern rules and the local facts switched on, or
only the first set, the counts.  For the second set the report gives, per
list and per group, its rules (a family known by its name, its fields
those of the first row of it in the byte order of the goals and then of
the lists), its local facts and its fixpoint blocks; and how many goals of
N_pred get a rule of a Prop-sorted family, of N_data a rule of a data
family and of N_local a local fact, and how many goals get any rule or
fact.  A row with the first set alone counts in none of these measures, as
absent, not as zero: their number is given beside them.

With --collect RESULT_DIR, the call prints the rows of the directory as one
TSV: the header line, then the rows in the byte order of the goals.  The
rows must all have the second set or all lack it.

The call fails, printing why on one line of stderr, when a list cannot be
read, is not named tuning-* or heldout-*, or has two result directories;
when a result directory is not one or names no list of FROZEN; when a
row file is not a header and one row of its own goal, with a count that is
a natural number and entries of the second set as goal_census.ml writes
them, each value a natural number or one of its words where it must be;
and when --collect finds rows with the second set and rows without it,
naming a few of each.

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
# The second set: three lists of entries and a count.
SPEC_LISTS = ("family_covers", "local_facts", "mutual_blocks")
SPEC_HEADER = "\t".join((HEADER,) + SPEC_LISTS + ("spec_errors",))
# The fields of the entries: those that are natural numbers, and those
# that are one of a few words.
COVER_COUNTS = ("leaves", "emitted", "weaker", "solved", "emitted1", "size1",
                "emitted0", "size0", "refused1", "refused0")
BLOCK_COUNTS = ("components", "with", "without")
COVER_WORDS = {"sort": ("prop", "data"), "differ": ("yes", "no")}
# The record of a hypothesis, "-" for one that could not be read.
RECORDS = ("full", "common", "none", "-")
# How many goals a refusal of --collect names.
NAMED_GOALS = 3
GROUPS = ("tuning-", "heldout-")
# The populations: a goal is in one when the sum of its fields is above 0.
POPULATIONS = (("N_pred", ("hyp_pred_at_ctor",)),
               ("N_data", ("hyp_data_at_ctor",)),
               ("N_local", ("hyp_pred_at_ctor", "hyp_data_at_ctor", "hyp_single_ctor")))


@dataclass
class Spec:
    """The second set of a row: the entries of its lists, each a name and
    its fields, and its errors."""
    entries: dict[str, list[tuple[str, dict[str, str]]]]
    errors: int


@dataclass
class Row:
    line: str
    goal: str
    lists: dict[str, list[str]]
    counts: dict[str, int]
    spec: Spec | None


def natural(path: Path, name: str, value: str) -> int:
    if not value.isascii() or not value.isdigit():
        raise LayoutError(
            f"{path}: {name} is {value!r}; expected a natural number")
    return int(value)


def one_of(path: Path, name: str, value: str, words: tuple[str, ...]) -> str:
    if value not in words:
        raise LayoutError(f"{path}: {name} is {value!r}; expected one of "
                          + ", ".join(words))
    return value


def read_entry(path: Path, field: str,
               text: str) -> tuple[str, dict[str, str]]:
    """An entry NAME|KEY=VALUE|... of the list FIELD, with its counts and
    its words checked."""
    name, *pairs = text.split("|")
    if not name or not all("=" in pair for pair in pairs):
        raise LayoutError(f"{path}: {field} has the entry {text!r}")
    values = dict(pair.split("=", 1) for pair in pairs)
    words: dict[str, tuple[str, ...]] = {
        "family_covers": {"eligible": ("yes", "no")},
        "local_facts": {"record": RECORDS},
        "mutual_blocks": {}}[field]
    counts = BLOCK_COUNTS if field == "mutual_blocks" else ()
    lists: tuple[str, ...] = ()
    if field == "family_covers" and values.get("eligible") == "yes":
        words = {**words, **COVER_WORDS}
        counts = COVER_COUNTS
        lists = ("survivors",)
    for key in (*words, *counts, *lists):
        if key not in values:
            raise LayoutError(f"{path}: {field} entry {name!r} has no {key}")
    for key, allowed in words.items():
        one_of(path, f"{key} of {name!r}", values[key], allowed)
    for key in counts:
        natural(path, f"{key} of {name!r}", values[key])
    for key in lists:
        if values[key] != "-":
            for value in values[key].split("/"):
                natural(path, f"{key} of {name!r}", value)
    for key in ("omitted", "stops"):
        try:
            reason_counts(values.get(key, "-"))
        except ValueError:
            raise LayoutError(f"{path}: {key} of {name!r} is "
                              f"{values[key]!r}; expected reasons with "
                              "their numbers") from None
    return name, values


def read_spec(path: Path, fields: list[str]) -> Spec:
    entries = {name: [read_entry(path, name, text)
                      for text in value.split(",")] if value else []
               for name, value in zip(SPEC_LISTS, fields)}
    return Spec(entries, natural(path, "spec_errors", fields[-1]))


def read_row(path: Path) -> Row:
    lines = layout.read_text(path).splitlines()
    if len(lines) != 2 or lines[0] not in (HEADER, SPEC_HEADER):
        raise LayoutError(f"{path}: not the census header and one row")
    fields = lines[1].split("\t")
    width = len(lines[0].split("\t"))
    if len(fields) != width:
        raise LayoutError(f"{path}: {len(fields)} fields; expected {width}")
    goal = fields[0]
    if goal != path.name.removesuffix(".tsv"):
        raise LayoutError(f"{path}: the row of {goal!r}")
    lists = {name: value.split(",") if value else []
             for name, value in zip(LISTS, fields[1:1 + len(LISTS)])}
    counts = {name: natural(path, name, value)
              for name, value in zip(COUNTS, fields[1 + len(LISTS):])}
    first = 1 + len(LISTS) + len(COUNTS)
    spec = read_spec(path, fields[first:]) if len(fields) > first else None
    return Row(lines[1], goal, lists, counts, spec)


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
        measures = []
        for (name, fields), (kind, gets) in zip(POPULATIONS, KINDS):
            rows = [row for row in self.rows.values()
                    if sum(row.counts[f] for f in fields) > 0]
            measures += [
                (f"{name} ({' + '.join(fields)} > 0)", len(rows)),
                (f"{name}: with {kind}",
                 sum(row.spec is not None and gets(row.spec)
                     for row in rows)),
                (f"{name}: without the second set",
                 sum(row.spec is None for row in rows))]
        measures.append(
            ("goals with a rule or a local fact",
             sum(gets_rule(spec, "prop") or gets_rule(spec, "data")
                 or gets_fact(spec) for _, spec in self.specs())))
        return measures

    def specs(self) -> list[tuple[tuple[str, str], Spec]]:
        """The goals with the second set, each with its list, in the byte
        order of the goals and then of the lists, each with its second
        set."""
        return sorted(((key, row.spec) for key, row in self.rows.items()
                       if row.spec is not None),
                      key=lambda item: (item[0][1], item[0][0]))

    def families(self) -> dict[str, dict[str, str]]:
        """The fields of each family of the second set, those of its first
        row in the byte order of the goals and then of the lists."""
        families: dict[str, dict[str, str]] = {}
        for _, spec in self.specs():
            for name, values in spec.entries["family_covers"]:
                families.setdefault(name, values)
        return families

    def spec_measures(self, reasons: dict[str, list[str]]) \
            -> list[tuple[str, int]]:
        specs = self.specs()
        families = self.families()
        eligible = [v for v in families.values() if v["eligible"] == "yes"]
        differ = {name for name, v in families.items()
                  if v["eligible"] == "yes" and v["differ"] == "yes"}
        hypotheses = [v for _, spec in specs
                      for _, v in spec.entries["local_facts"]]
        blocks = {name: v for _, spec in specs
                  for name, v in spec.entries["mutual_blocks"]}

        def total(values: list[dict[str, str]], key: str) -> int:
            return sum(int(v[key]) for v in values)

        def tally(key: str) -> dict[str, int]:
            counts: dict[str, int] = {}
            for v in eligible:
                for reason, count in reason_counts(v.get(key, "-")):
                    counts[reason] = counts.get(reason, 0) + count
            return counts

        omitted = tally("omitted")
        stops = tally("stops")
        records = [v["record"] for v in hypotheses]
        none = [v.get("reason", "") for v in hypotheses
                if v["record"] == "none"]
        measures = [
            ("goals with the second set", len(specs)),
            ("goals with the first set alone", len(self.rows) - len(specs)),
            ("distinct families with a cover", len(eligible))]
        measures += [(f"families not eligible: {reason}",
                      sum(v["eligible"] == "no" and v.get("reason") == reason
                          for v in families.values()))
                     for reason in reasons["eligible"]]
        measures += [
            ("families with a leaf below the root",
             sum(int(v["leaves"]) > 0 for v in eligible)),
            ("leaves below the root", total(eligible, "leaves")),
            ("survivors at those leaves",
             sum(int(n) for v in eligible if v["survivors"] != "-"
                 for n in v["survivors"].split("/"))),
            ("rules emitted", total(eligible, "emitted"))]
        measures += [(f"rules omitted: {reason}", omitted.get(reason, 0))
                     for reason in reasons["omitted"]]
        measures += [(f"leaves not split: {reason}", stops.get(reason, 0))
                     for reason in reasons["stops"]]
        measures += [
            ("rules emitted, conservative mode", total(eligible, "emitted1")),
            ("their size, conservative mode", total(eligible, "size1")),
            ("rules emitted, emitted mode", total(eligible, "emitted0")),
            ("their size, emitted mode", total(eligible, "size0")),
            ("splits refused conservative, admitted emitted",
             total(eligible, "refused1")),
            ("splits refused emitted, admitted conservative",
             total(eligible, "refused0")),
            ("families whose cover differs between the modes", len(differ)),
            ("goals with such a family",
             sum(any(name in differ
                     for name, _ in spec.entries["family_covers"])
                 for _, spec in specs)),
            ("fields with a weaker guard, emitted rules",
             total(eligible, "weaker")),
            ("fields solved, emitted rules", total(eligible, "solved")),
            ("hypotheses", len(hypotheses)),
            ("hypotheses with a full local fact", records.count("full")),
            ("hypotheses with a common local fact", records.count("common"))]
        measures += [(f"hypotheses without a fact: {reason}",
                      none.count(reason))
                     for reason in reasons["none"]]
        measures += [
            ("hypotheses not read", records.count("-")),
            ("distinct mutual blocks", len(blocks)),
            ("their components", total(list(blocks.values()), "components")),
            ("their components with a constant",
             total(list(blocks.values()), "with")),
            ("their components without a constant",
             total(list(blocks.values()), "without")),
            ("goals with a mutual block",
             sum(bool(spec.entries["mutual_blocks"]) for _, spec in specs)),
            ("goals with spec_errors > 0",
             sum(spec.errors > 0 for _, spec in specs))]
        return measures

    def spec_reasons(self) -> dict[str, set[str]]:
        """The reasons of each kind that the measures name."""
        families = self.families().values()
        hypotheses = [v for _, spec in self.specs()
                      for _, v in spec.entries["local_facts"]]
        return {
            "eligible": {v.get("reason", "") for v in families
                         if v["eligible"] == "no"},
            "omitted": {reason for v in families
                        for reason, _ in reason_counts(v.get("omitted", "-"))},
            "stops": {reason for v in families
                      for reason, _ in reason_counts(v.get("stops", "-"))},
            "none": {v.get("reason", "") for v in hypotheses
                     if v["record"] == "none"}}


def reason_counts(value: str) -> list[tuple[str, int]]:
    """The reasons of a field "<reason>:<n>/...", "-" for none, each with
    its number; ValueError for another value."""
    if value == "-":
        return []
    counts = []
    for item in value.split("/"):
        reason, _, count = item.rpartition(":")
        if not reason or not count.isascii() or not count.isdigit():
            raise ValueError(item)
        counts.append((reason, int(count)))
    return counts


def gets_rule(spec: Spec, sort: str) -> bool:
    """Whether a goal gets a rule of one of its families of the sort SORT,
    "prop" or "data", at the charging mode of its census."""
    return any(v["eligible"] == "yes" and v["sort"] == sort
               and int(v["emitted"]) > 0
               for _, v in spec.entries["family_covers"])


def gets_fact(spec: Spec) -> bool:
    """Whether a goal gets a local fact of one of its hypotheses, full or
    common."""
    return any(v["record"] in ("full", "common")
               for _, v in spec.entries["local_facts"])


# What each population of POPULATIONS is paired with: the goals of it that
# get a rule or a fact of its own kind.
KINDS = (("a rule of a Prop-sorted family",
          lambda spec: gets_rule(spec, "prop")),
         ("a rule of a data family", lambda spec: gets_rule(spec, "data")),
         ("a local fact", gets_fact))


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
    spec_errors = goal_lines(
        censuses, lambda c: [f"`{goal}` ({spec.errors})"
                             for (_, goal), spec in c.specs()
                             if spec.errors])
    reasons: dict[str, list[str]] = {
        kind: sorted(set().union(*(census.spec_reasons()[kind]
                                   for census in censuses.values())))
        for kind in ("eligible", "omitted", "stops", "none")}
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
        "## Rules, local facts and blocks\n\n"
        "Read from the rows with the second set of fields; a row with the "
        "first set alone has none of them, which are absent there, not "
        "zero, and counts only among the goals with the first set alone.  "
        "A family is known "
        "by its name, with the fields of its first row in the byte order "
        "of the goals and then of the lists; a block by its constants.\n\n"
        + table(columns,
                transposed(censuses,
                           lambda census: census.spec_measures(reasons))),
        "## Rows with errors in the second set\n\n"
        "The goal and its errors; the row is counted.\n\n"
        + "\n".join(spec_errors),
    ]
    return "\n\n".join(sections) + "\n"


def collect(directory: str) -> str:
    rows = read_rows(Path(directory))
    kinds = {row.spec is None for row in rows.values()}
    if len(kinds) > 1:
        def named(first_alone: bool) -> str:
            goals = sorted(goal for goal, row in rows.items()
                           if (row.spec is None) == first_alone)
            more = len(goals) - NAMED_GOALS
            return (", ".join(goals[:NAMED_GOALS])
                    + (f" and {more} more" if more > 0 else ""))
        raise LayoutError(f"{directory}: rows with the second set of fields "
                          f"({named(False)}) and rows without it "
                          f"({named(True)})")
    header = HEADER if kinds == {True} else SPEC_HEADER
    return "".join(line + "\n" for line in
                   [header] + [rows[goal].line for goal in sorted(rows)])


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
