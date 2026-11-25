#!/usr/bin/env python3
"""Summarize a complete result directory of the paired runner as Markdown on
standard output: the endpoint of every arm and round over all goals of the
list, the comparison of a control and a candidate, strata, diagnostics and
the record of proof assumptions.  eval/README.md ("Summarizing a paired
run") defines every table; paired_summary.py computes the terms."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import statistics
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import paired_layout as layout  # noqa: E402
import paired_summary as summary  # noqa: E402
from paired_layout import LayoutError  # noqa: E402
from szs_status import REPLAY_STATUSES  # noqa: E402

# The stratum of the goals of the list that a strata file does not name.
UNLABELLED = "unlabelled"
# The number of paired rounds the decision rule takes.
DECISION_ROUNDS = 3
# How many characters of a commit or a digest the summary shows.
SHORT = 12


def read_strata(path: Path, goals: tuple[str, ...]) -> dict[str, list[str]]:
    """The strata of a strata file: one line per goal, its name and then one
    or more labels, separated by TABs; blank lines and lines beginning with #
    are skipped.  A name the list does not have, a goal named twice, an empty
    label, a label repeated on a line and the label UNLABELLED are errors.
    The goals of the list the file does not name form the stratum
    UNLABELLED.  Each stratum's goals are in the order of the list; the
    strata are in the byte order of their labels, UNLABELLED last."""
    listed = set(goals)
    labels: dict[str, list[str]] = {}
    for number, line in enumerate(layout.read_text(path).splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        where = f"{path}:{number}"
        goal, *names = line.split("\t")
        if not names:
            raise LayoutError(f"{where}: a goal without a label; expected the goal and labels separated by TABs")
        if goal not in listed:
            raise LayoutError(f"{where}: {goal!r} is not a goal of the list")
        if goal in labels:
            raise LayoutError(f"{where}: goal {goal} is named twice")
        if any(not name or name != name.strip() for name in names) or len(set(names)) != len(names):
            raise LayoutError(f"{where}: an empty, blank-padded or repeated label")
        if UNLABELLED in names:
            raise LayoutError(f"{where}: the label {UNLABELLED} is the summarizer's own")
        labels[goal] = names
    strata = {name: [goal for goal in goals if name in labels.get(goal, ())]
              for name in sorted({name for names in labels.values() for name in names})}
    rest = [goal for goal in goals if goal not in labels]
    if rest:
        strata[UNLABELLED] = rest
    return strata


def table(header: list[str], rows: list[list], align: str = "l") -> str:
    """A Markdown table, column i aligned left or right as ALIGN[i] is l or
    r; the columns after ALIGN are aligned right.  A | in a value, such as
    one of a preamble, is escaped."""
    align = align.ljust(len(header), "r")
    lines = ["| " + " | ".join(header) + " |",
             "|" + "|".join(":---" if a == "l" else "---:" for a in align) + "|"]
    lines += ["| " + " | ".join(str(value).replace("|", "\\|") for value in row) + " |" for row in rows]
    return "\n".join(lines)


def fraction(count: int, total: int) -> str:
    return f"{count}/{total} ({100 * count / total:.1f}%)" if total else f"{count}/0"


def seconds(value: float | None) -> str:
    return "—" if value is None else f"{value:.1f}"


def number(value: float) -> str:
    return str(int(value)) if float(value).is_integer() else f"{value:.1f}"


def cell_list(cells: list[str]) -> str:
    return " ".join(f"`{cell}`" for cell in cells) or "none"


def goal_list(goals: list[str]) -> str:
    return ", ".join(f"`{goal}`" for goal in goals) if goals else "none"


def invocation_list(numbers: list[int]) -> str:
    return ", ".join(map(str, numbers)) or "none"


def median(values: list[float]) -> str:
    return number(statistics.median(values)) if values else "—"


class Report:
    """The summary of RUN, a section after another, with the pair PAIR
    (control, candidate) and the strata STRATA when they are given."""

    def __init__(self, run: summary.PairedRun, directory: str, pair: tuple[str, str] | None,
                 strata: dict[str, list[str]] | None, strata_path: str | None) -> None:
        self.run = run
        self.directory = directory
        self.pair = pair
        self.strata = strata
        self.strata_path = strata_path
        self.parts: list[str] = []
        self.paired = summary.paired_goals(run, *pair) if pair else None

    def label(self, arm: str) -> str:
        return f"{arm} (reference)" if self.run.arms[arm].legacy else arm

    def add(self, *texts: str) -> None:
        self.parts.extend(texts)

    def round_header(self, *first: str) -> list[str]:
        return [*first, *(f"round {r}" for r in self.run.rounds)]

    def text(self) -> str:
        self.header()
        self.endpoint()
        if self.pair:
            self.comparison()
        self.extra()
        if self.strata is not None:
            self.by_stratum()
        self.diagnostics()
        self.assumptions()
        return "\n\n".join(self.parts) + "\n"

    # -- The run ------------------------------------------------------------

    def header(self) -> None:
        run = self.run
        settings = run.settings
        rounds = len(run.rounds)
        lines = [
            f"- Directory: `{self.directory}`, as given on the command line.",
            f"- List: {len(run.goals)} goals (`list.txt`, sha256 `{settings['list_sha256'][:12]}`), "
            f"prepared by `{' '.join(run.prepare)}`; {self.list_file()}",
            f"- Cells: {' '.join(f'`{c}`' for c in run.cells)}; provers: "
            f"{' '.join(f'`{p}`' for p in run.provers)}; ATP limit {number(run.atp_time)} s; "
            f"mode `{settings['mode']}`.",
            f"- Rounds: {rounds}. A stable gain or loss below is a goal reconstructed in all {rounds} "
            "rounds of one arm and in none of the other; the decision rule takes "
            f"{DECISION_ROUNDS} paired rounds ({DECISION_ROUNDS}/{DECISION_ROUNDS} against "
            f"0/{DECISION_ROUNDS}) and reruns its intermittent differences in one additional block of "
            f"{DECISION_ROUNDS} rounds, run in a new output directory with the two arms (the runner "
            "refuses to raise `--rounds` for some of a directory's arms) and read on its own, "
            + ("so these are its stable differences." if rounds == DECISION_ROUNDS
               else f"so with {rounds} rounds these are not its stable differences."),
            self.frozen_configuration(),
            self.libraries(),
        ]
        rows = []
        for name, arm in run.arms.items():
            if arm.external:
                made = f"external, based on `{arm.based_on}`"
            elif arm.legacy:
                made = f"legacy plugin of `{arm.prefix}`"
            elif arm.prefix:
                made = f"plugin of `{arm.prefix}`"
            else:
                made = "workspace plugin"
            generation = run.generation(name)
            commit = f"`{generation['commit'][:SHORT]}`" + (
                " (modified)" if generation["worktree_modified"] else "")
            digest = "—" if arm.external else f"`{generation['plugin']['digest'][:SHORT]}`"
            prover_runs, replays = summary.arm_invocations(run, name)
            rows.append([self.label(name), made, f"`{arm.preamble}`" if arm.preamble else "", digest, commit,
                         invocation_list(prover_runs), invocation_list(replays)])
        self.add("# Paired run", "## Run", "\n".join(lines),
                 table(["arm", "problems made by", "preamble", "plugin digest", "runner commit",
                        "prover runs by", "replays by"], rows, align="lllllll"),
                 "`plugin digest`: the start of the digest of the plugin that generated the arm's problems "
                 "and replays its outputs, which identifies the build (an external arm is replayed by the "
                 "plugin of the arm it is based on). `runner commit`: the runner's commit when the arm was "
                 "generated, `(modified)` with changes in its working tree; it is not the commit of a "
                 "prefix arm's plugin. `prover runs by`: the invocations below that ran the prover runs "
                 "of the arm's cells, a tied cell counting by the run it copied; `replays by`: those that "
                 "compiled its replays.")
        self.invocations()

    def list_file(self) -> str:
        """Whether the list the run was made from is a tracked, unmodified
        file of eval/frozen, by its name only, as the manifest records it."""
        recorded = self.run.manifest["list"]
        path = Path(recorded["path"])
        frozen = path.parent.parts[-2:] == ("eval", "frozen")
        if not frozen:
            return f"**not a frozen list**: `{path.name}` is not a file of `eval/frozen`."
        if not recorded["tracked_unmodified"]:
            return (f"**not a frozen list**: `{path.name}` of `eval/frozen` was untracked or modified when "
                    "the run began.")
        return f"the file `{path.name}` of `eval/frozen`, tracked and unmodified when the run began."

    def frozen_configuration(self) -> str:
        differences = summary.frozen_differences(self.run)
        if not differences:
            return ("- Frozen configuration: the cells, provers, ATP limit and rounds are those of "
                    "`eval/frozen/cells.env`.")
        return ("- **Not the frozen configuration** of `eval/frozen/cells.env`: " + "; ".join(
            f"`{name}` is `{value}` here, `{frozen}` there" for name, value, frozen in differences) + ".")

    def libraries(self) -> str:
        packages = self.run.manifest["packages"]
        if packages is None:
            return ("- Libraries: not recorded, since the runner found no readable "
                    "`.opam-switch/switch-state` in the opam switch of its `rocq`.")
        found = layout.library_packages(packages)
        return ("- Libraries, the `rocq-*` and `coq-*` packages of the opam switch of the runner's `rocq`, "
                "to which the directory is bound: "
                + (", ".join(f"`{name}` {found[name]}" for name in sorted(found)) or "none") + ".")

    def invocations(self) -> None:
        run = self.run
        recorded = run.manifest["invocations"]
        used = summary.row_invocations(run)
        rows = [[number, f"`{recorded[number]['commit'][:SHORT]}`", recorded[number]["jobs"],
                 "**modified**" if recorded[number]["worktree_modified"] else "unmodified"]
                for number in used]
        parts = [
            "### Invocations",
            f"{len(used)} of the {len(recorded)} invocations of the runner on the directory wrote the rows "
            "read here (the last row of every cell and the row of every compilation). A **modified** "
            "worktree had tracked files that differ from the commit, which then does not identify the "
            "harness.",
            table(["invocation", "commit", "jobs", "worktree"], rows, align="rlrl"),
        ]
        if self.pair:
            control, candidate = self.pair
            apart, shared = summary.unpaired_in_time(run, control, candidate)
            if apart:
                parts.append(
                    f"{apart} of the {shared} cells of goals of the list that both `{self.label(control)}` "
                    f"and `{self.label(candidate)}` have, by round, cell, prover and goal, were run by two "
                    "invocations, a tied cell counting by the run it copied. Such cells are not paired in "
                    "time: this matters for the cost and for the results near the time limit, not for the "
                    "ties, which are exact by bytes.")
            else:
                parts.append(f"Every cell of the pair `{self.label(control)}` and `{self.label(candidate)}` "
                             "was run in one invocation.")
        self.add(*parts)

    # -- The endpoint -------------------------------------------------------

    def endpoint_rows(self, goals: list[str], cells: list[str] | None = None, first=None, arms=None,
                      provers: list[str] | None = None) -> list[list]:
        """A row per arm (of ARMS, by default every arm): FIRST(arm), by
        default the arm's label, then the endpoint on GOALS in each round,
        counting the outputs of CELLS and PROVERS (by default all)."""
        run = self.run
        chosen = set(goals)
        return [
            [*(first(arm) if first else [self.label(arm)]),
             *(fraction(len(summary.reconstructed(run, arm, r, cells, provers) & chosen), len(goals))
               for r in run.rounds)]
            for arm in arms or run.arms
        ]

    def endpoint(self) -> None:
        run = self.run
        goals = list(run.goals)
        self.add(
            "## Endpoint",
            f"Goals of the list reconstructed in each round, over all {len(goals)} goals of the list: a goal "
            "counts in a round when an output of at least one of its cells and provers in that round has a "
            "`Success` result. Goals without a problem, timeouts, failed reconstructions and replays without "
            "a result stay in the denominator. A goal with a problem in one arm only counts in that arm's "
            "endpoint alone, and stays in the denominator of every arm. Each round is scored on its own.",
            table(self.round_header("arm"), self.endpoint_rows(goals)),
            "### By premise count",
            "The same, counting the outputs of one cell only.",
            table(self.round_header("arm", "cell"), [
                row for cell in run.cells
                for row in self.endpoint_rows(goals, [cell], lambda arm, cell=cell: [self.label(arm), f"`{cell}`"])
            ], align="ll"),
        )
        self.by_prover()

    def by_prover(self) -> None:
        run = self.run
        goals = list(run.goals)
        groups = [(f"`{prover}`", [prover]) for prover in run.provers]
        light = summary.light_provers(run)
        if light:
            groups.append((f"light: {cell_list(light)}", light))
        self.add(
            "### By prover (diagnostic)",
            "A diagnostic, not the endpoint: the same over all cells, counting the outputs of one prover "
            "only" + (", and of the light provers only (`PROVERS_LIGHT` of `eval/frozen/cells.env`)"
                      if light else "") + ".",
            table(self.round_header("arm", "provers"), [
                row for name, provers in groups
                for row in self.endpoint_rows(goals, first=lambda arm, name=name: [self.label(arm), name],
                                              provers=provers)
            ], align="ll"),
        )

    # -- The pair -----------------------------------------------------------

    def comparison(self) -> None:
        run = self.run
        control, candidate = self.pair
        rounds = len(run.rounds)
        whole = summary.compare(run, control, candidate, self.paired)
        lone = summary.compare(run, control, candidate, summary.unpaired(run, control, candidate))
        self.add(
            f"## Pair: candidate `{self.label(candidate)}` against control `{self.label(control)}`",
            f"On the {len(self.paired)} paired goals: the goals of the list with a problem in both arms "
            "(in some cell) or in neither; the unpaired goals are left out. A stable gain is a goal the "
            f"candidate reconstructs in every one of the {rounds} rounds and the control in none (see Run "
            "on the number of rounds); a stable loss the reverse; an intermittent difference any other goal "
            "whose rounds differ between the arms (1: reconstructed in that round, round 1 first).",
            table(["cells", "stable gains", "stable losses", "intermittent"], [
                [label, len(c.gains), len(c.losses), len(c.intermittent)]
                for label, c in [("all", whole)] + [
                    (f"`{cell}`", summary.compare(run, control, candidate, self.paired, [cell]))
                    for cell in run.cells]
            ]),
            f"Stable gains: {goal_list(whole.gains)}.",
            f"Stable losses: {goal_list(whole.losses)}.",
            f"{len(lone.losses)} unpaired goals are reconstructed in every control round and no candidate "
            f"round, and {len(lone.gains)} in every candidate round and no control round: see Unpaired goals.",
            "### Intermittent differences",
            table(["goal", "control", "candidate"], [[f"`{g}`", c, d] for g, c, d in whole.intermittent], align="lll")
            if whole.intermittent else "None.",
        )
        self.unpaired()
        self.affected()

    def unpaired(self) -> None:
        run = self.run
        control, candidate = self.pair
        lone = summary.unpaired(run, control, candidate)
        before = summary.round_patterns(run, control, lone)
        after = summary.round_patterns(run, candidate, lone)

        def cells(arm: str, goal: str) -> str:
            return cell_list([c for c in run.cells if c in run.problem_cells(arm, goal)])

        def stable(goal: str) -> str:
            if all(before[goal]) and not any(after[goal]):
                return "control"
            if all(after[goal]) and not any(before[goal]):
                return "candidate"
            return "—"

        def why(arm: str, goal: str, among: list[str] | None = None) -> str:
            return self.reasons(summary.missing_reasons(run, arm, goal, among))

        differing = summary.differing_cells(run, control, candidate)
        self.add(
            "### Unpaired goals",
            "Goals of the list with a problem in some cell in one arm of the pair and in no cell in the "
            "other, with the cells that have one and the rounds of each arm (1: reconstructed in that "
            "round, round 1 first). They stay in the denominator of both arms' endpoint and are in no "
            "comparison of the pair. `stable in`: `control` for a goal reconstructed in every round of the "
            "control and in no round of the candidate, `candidate` the reverse. `control why` and "
            "`candidate why`: the reason of the arm's `generation.tsv` (see Generation reasons) at each "
            "cell without a problem, with its notice.",
            table(["goal", "control", "candidate", "control rounds", "candidate rounds", "stable in",
                   "control why", "candidate why"], [
                [f"`{goal}`", cells(control, goal), cells(candidate, goal),
                 summary.pattern_text(before[goal]), summary.pattern_text(after[goal]), stable(goal),
                 why(control, goal), why(candidate, goal)] for goal in lone
            ], align="llllllll") if lone else "None.",
            "Goals with a problem in both arms but not in the same cells are paired, and in the affected "
            "subset: " + (", ".join(
                f"`{goal}` (control only: {cell_list(before)}"
                + (f", where the candidate has {why(candidate, goal, before)}" if before else "")
                + f"; candidate only: {cell_list(after)}"
                + (f", where the control has {why(control, goal, after)}" if after else "") + ")"
                for goal, before, after in differing) or "none") + ".",
        )

    @staticmethod
    def reasons(found: list[tuple[str, str, list[str]]]) -> str:
        """The reasons of summary.missing_reasons, each with its cells and
        notice; "—" for none."""
        return "; ".join(
            f"`{reason}` at {cell_list(cells)}" + (f": {notice}" if notice != layout.NONE else "")
            for reason, notice, cells in found) or "—"

    def affected(self) -> None:
        run = self.run
        control, candidate = self.pair
        subset = summary.affected(run, control, candidate)
        lines = [
            "### Affected subset",
            f"Paired goals with at least one cell whose problem differs between the two arms (by sha256, or "
            f"present in one arm only): {len(subset.goals)} of the {len(self.paired)} paired goals (see Pair). "
            f"Byte-identical "
            f"cells: {subset.identical} of the {subset.shared} cells of goals of the list that both arms have.",
        ]
        if subset.goals:
            within = summary.compare(run, control, candidate, subset.goals)
            lines += [
                table(self.round_header("arm"), self.endpoint_rows(subset.goals, arms=[control, candidate])),
                f"Within it, stable gains: {goal_list(within.gains)}; stable losses: {goal_list(within.losses)}.",
            ]
        else:
            lines.append("The affected subset is empty.")
        self.add(*lines)

    def extra(self) -> None:
        extra = summary.extra_goals(self.run)
        self.add(
            "## Extra goals",
            "Goals with a problem or a prover row in the directory that the list does not name; they are in "
            "no numerator and no denominator, and in no table below.",
            table(["goal", "arms with problems", "arms with prover rows"], [
                [f"`{goal}`", " ".join(map(self.label, problems)) or "none", " ".join(map(self.label, rows)) or "none"]
                for goal, problems, rows in extra
            ], align="lll") if extra else "None.",
        )

    # -- Strata -------------------------------------------------------------

    def by_stratum(self) -> None:
        run = self.run
        rows = [
            row for name, goals in self.strata.items()
            for row in self.endpoint_rows(goals, first=lambda arm, name=name, goals=goals:
                                          [f"`{name}`", len(goals), self.label(arm)])
        ]
        parts = [
            "## Strata",
            f"From `{self.strata_path}`; the goals of the list it does not name are the stratum "
            f"`{UNLABELLED}`. A goal is in every stratum it is labelled with. The endpoint on the goals of "
            "each stratum:",
            table(self.round_header("stratum", "goals", "arm"), rows, align="lrl"),
        ]
        if self.pair:
            paired = set(self.paired)
            comparisons = [
                (name, summary.compare(run, *self.pair, [goal for goal in goals if goal in paired]))
                for name, goals in self.strata.items()
            ]
            parts += [
                "The pair on the paired goals of each stratum:",
                table(["stratum", "stable gains", "stable losses", "intermittent", "gains", "losses"], [
                    [f"`{name}`", len(c.gains), len(c.losses), len(c.intermittent),
                     goal_list(c.gains), goal_list(c.losses)] for name, c in comparisons
                ], align="lrrrll"),
            ]
        self.add(*parts)

    # -- Diagnostics --------------------------------------------------------

    def diagnostics(self) -> None:
        self.add("## Diagnostics",
                 "None of these numbers is the endpoint. They count the goals of the list only.")
        self.statuses()
        self.attempts()
        self.generation()
        self.generation_reasons()
        self.problems()
        self.capped_time()

    def statuses(self) -> None:
        run = self.run
        counts = summary.status_counts(run)
        seen = {status for counter in counts.values() for status in counter}
        columns = [s for s in REPLAY_STATUSES if s in seen] + sorted(
            seen - set(REPLAY_STATUSES) - {layout.NO_STATUS}) + [layout.NO_STATUS]
        rows = []
        for arm in run.arms:
            for cell in run.cells:
                for prover in run.provers:
                    rows.append([self.label(arm), f"`{cell}`", prover, *(
                        " / ".join(str(counts.get((arm, r, cell, prover), Counter())[s]) for r in run.rounds)
                        for s in columns), summary.goals_without_problem(run, arm, cell)])
        self.add(
            "### ATP statuses",
            "Per arm, cell and prover, the outputs with each status, in rounds "
            f"{' / '.join(str(r) for r in run.rounds)}: the first SZS status of the output (`none`: no "
            "status line, such as a prover killed at its time limit). `no problem`: the goals of the list "
            "without a problem in the cell, which no prover ran on, in every round.",
            table(["arm", "cell", "prover", *columns, "no problem"], rows, align="lll"),
        )

    def attempts(self) -> None:
        run = self.run
        rows = []
        for arm in run.arms:
            for r in run.rounds:
                tried = summary.attempts(run, arm, r)
                rows.append([self.label(arm), r, tried.replays, tried.success, tried.failure, tried.no_result,
                             "—" if tried.rate is None else f"{100 * tried.rate:.1f}%",
                             tried.unreplayed_contradictory])
        self.add(
            "### Reconstruction attempts",
            "Per arm and round, the replays: the outputs whose status the arm's plugin replays, each attempted "
            "once by a finished compilation (the `replays` column of `replays.tsv`); `Success` and `Failure` "
            "results; `no result`, replays during which the plugin raised (`no_result`); the rate of `Success` "
            "over the replays; and the `ContradictoryAxioms` outputs a legacy plugin leaves unreplayed "
            "(`unreplayed_contradictory`).",
            table(["arm", "round", "replays", "Success", "Failure", "no result", "rate",
                   "unreplayed ContradictoryAxioms"], rows),
        )

    def generation(self) -> None:
        run = self.run
        rows = [[self.label(arm), seconds(run.generation(arm)["wall_seconds"]),
                 seconds(run.generation(arm)["cpu_seconds"])] for arm in run.arms]
        self.add(
            "### Generation time",
            "The wall and CPU time, in seconds, of the whole compilation that writes an arm's problems: Rocq "
            "checking the files, premise selection and translation, for all cells together; for a reference "
            "arm, for all the cells its hook writes. No finer time of the translation exists. An external "
            "arm's problems were made elsewhere (—).",
            table(["arm", "wall s", "CPU s"], rows),
        )

    def generation_reasons(self) -> None:
        run = self.run
        counts = {arm: summary.reason_counts(run, arm) for arm in run.arms}
        seen = {reason for by_cell in counts.values() for counter in by_cell.values() for reason in counter}
        columns = [layout.PROBLEM] + [reason for reason in layout.REASONS[1:] if reason in seen] + sorted(
            seen - set(layout.REASONS))
        rows = [[self.label(arm), f"`{cell}`", *(counts[arm][cell][reason] for reason in columns)]
                for arm in run.arms for cell in run.cells]
        errors = [[self.label(arm), f"`{goal}`", f"`{cell}`", notice]
                  for arm in run.arms for goal, cell, notice in summary.translation_errors(run, arm)]
        self.add(
            "### Generation reasons",
            "Per arm and cell, the goals of the list by the reason of the arm's `generation.tsv`: "
            "`problem`, the problem is there; `not-a-proposition`; `error`, a notice of the translation; "
            "`not-attempted`, the hook stopped at an earlier cell; `unknown`, a legacy log without the "
            "goal; `absent`, an external arm's goal without a problem. Every goal without a problem stays "
            "in the denominator of the endpoint.",
            table(["arm", "cell", *(f"`{reason}`" for reason in columns)], rows, align="ll"),
            "Translation errors (`error`), with the first line of the notice:",
            table(["arm", "goal", "cell", "notice"], errors, align="llll") if errors else "None.",
        )

    def problems(self) -> None:
        run = self.run
        rows, arity_rows = [], []
        for arm in run.arms:
            for cell in run.cells:
                found = [row for (c, goal), row in run.problems[arm].items() if c == cell and goal in run.listed]
                arities: Counter = Counter()
                symbols = []
                for row in found:
                    pairs = [] if row["symbols_by_arity"] == layout.NONE else [
                        tuple(map(int, item.split(":"))) for item in row["symbols_by_arity"].split()]
                    arities.update(dict(pairs))
                    symbols.append(sum(count for _, count in pairs))
                rows.append([self.label(arm), f"`{cell}`", len(found), sum(int(row["bytes"]) for row in found),
                             *(median([int(row[column]) for row in found])
                               for column in ("bytes", "formulas", "lifted_symbols")),
                             median(symbols)])
                arity_rows.append([self.label(arm), f"`{cell}`",
                                   " ".join(f"{a}:{arities[a]}" for a in sorted(arities)) or "—"])
        self.add(
            "### Problems",
            "Per arm and cell, from `problems.tsv`: the problems, their total bytes, and the median per problem "
            "of the bytes, the annotated formulas, the lifted symbols and the symbols (the distinct functors "
            "and constants at each arity, summed over the arities).",
            table(["arm", "cell", "problems", "bytes", "median bytes", "median formulas",
                   "median lifted symbols", "median symbols"], rows, align="ll"),
            "Symbols by arity, `<arity>:<count>`: each problem's distinct symbols of that arity, summed over "
            "the problems of the cell.",
            table(["arm", "cell", "symbols by arity"], arity_rows, align="lll"),
        )

    def capped_time(self) -> None:
        run = self.run
        rows = []
        for arm in run.arms:
            caveat = summary.cost_caveat(run.arms[arm])
            for r in run.rounds:
                time = summary.capped_time(run, arm, r)
                rows.append([self.label(arm), r, seconds(time.generation), seconds(time.atp),
                             seconds(time.replay), seconds(time.total), caveat and f"this arm {caveat}"])
        parts = []
        if self.pair:
            control, candidate = self.pair
            differences = summary.cost_differences(run, control, candidate)
            if differences is None:
                parts.append("The totals of the pair are not comparable: " + "; ".join(
                    f"`{self.label(arm)}` {summary.cost_caveat(run.arms[arm])}" for arm in self.pair
                    if summary.cost_caveat(run.arms[arm])) + ".")
            else:
                parts.append(
                    f"The total of the candidate `{candidate}` minus that of the control `{control}`, per round: "
                    + ", ".join(f"round {r} {d:+.1f}" for r, d in zip(run.rounds, differences))
                    + " CPU seconds. The cost rule compares these numbers: it asks for a reduction in every "
                    "paired round, at unchanged coverage.")
        self.add(
            "### Aggregate capped time",
            f"Per arm and round, in CPU seconds: the generation's CPU time (as above, the same in every "
            f"round), plus the CPU time of every scheduled prover run capped at the ATP limit of "
            f"{number(run.atp_time)} s (every goal of the list, cell and prover of the run: a goal without a "
            f"problem in a cell is charged the limit for each prover, a tied cell the time of the run it "
            f"copied), plus the CPU time of the round's compilations in reconstr mode (`replays.tsv`). The "
            f"cost rule compares the total. `note`: why an arm has no total (an external arm) or a total "
            f"that is not comparable with another arm's (a reference arm).",
            table(["arm", "round", "generation", "ATP (capped)", "replay", "total", "note"], rows, align="lrrrrrl"),
            *parts,
        )

    # -- Proof assumptions --------------------------------------------------

    def assumptions(self) -> None:
        run = self.run
        rows = [[self.label(arm), r, len(summary.reconstructed(run, arm, r)), len(summary.dep_only(run, arm, r))]
                for arm in run.arms for r in run.rounds]
        self.add(
            "## Proof assumptions",
            "`dep-only`: the goals of the endpoint whose every `Success` in the round has a tactic with a marker "
            "of dependent elimination (`dep: on` among its options, or a step `sdepinvert`). Such a proof may "
            "rest on `eq_rect_eq` or `JMeq_eq`. The marker is read from the tactic text: a marked proof may "
            "use no axiom, and an axiom that comes in through a cited lemma has no marker.",
            table(["arm", "round", "reconstructed", "dep-only"], rows),
        )


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="summarize-paired.py",
        description="Summarize a complete result directory of run-paired-eval.sh as Markdown.",
    )
    parser.add_argument("dir", metavar="DIR", help="the result directory")
    parser.add_argument("--control", metavar="A", help="the control arm of the pair")
    parser.add_argument("--candidate", metavar="B", help="the candidate arm of the pair")
    parser.add_argument("--strata", metavar="FILE", help="goal and stratum labels per line, TAB-separated")
    args = parser.parse_args(argv)
    if (args.control is None) != (args.candidate is None):
        parser.error("--control and --candidate go together")
    if args.control is not None and args.control == args.candidate:
        parser.error("--control and --candidate name the same arm")
    return args


def main(argv: list[str]) -> int:
    args = parse_args(argv)
    try:
        run = summary.read_run(Path(args.dir))
        pair = None
        if args.control is not None:
            for name in (args.control, args.candidate):
                if name not in run.arms:
                    raise LayoutError(f"{name} is not an arm of {args.dir}: its arms are {' '.join(run.arms)}")
            pair = (args.control, args.candidate)
        strata = read_strata(Path(args.strata), run.goals) if args.strata else None
        text = Report(run, args.dir, pair, strata, args.strata).text()
    except (LayoutError, OSError) as error:
        print(f"summarize-paired.py: {layout.describe(error)}", file=sys.stderr)
        return 2
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
