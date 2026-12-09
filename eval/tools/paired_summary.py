"""The goal-level results of a complete result directory of the paired runner,
read through paired_layout.py, and the terms computed from them that every
summary of such a directory shares: the endpoint, the comparison of a
control and a candidate arm, the unpaired and extra goals, the affected
subset, the ATP statuses, the reconstruction attempts, the capped time and
the marker of dependent elimination; and the Markdown of their tables and
of the description of a run.
summarize-paired.py prints them, with the invocations that ran the rows, the
comparison with the frozen configuration and the reasons of the generation;
eval/README.md ("Summarizing a paired run") defines them."""

from __future__ import annotations

import math
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

import paired_layout as layout
from paired_layout import Arm, LayoutError

# The outcomes of the replay of a cell's output.
SUCCESS = layout.SUCCESS
FAILURE = layout.FAILURE
# Replayed by a finished compilation, without a result: the plugin raised.
NO_RESULT = "no_result"
# An output whose status the arm's plugin does not replay.
NOT_REPLAYED = "not_replayed"
# The stable differences of a candidate against a control.
GAIN = "gain"
LOSS = "loss"
# The number of paired rounds the decision rule takes.
DECISION_ROUNDS = 3


class IncompleteError(LayoutError):
    """A result directory with a cell, a compilation or a generation not
    finished; the message says what, in one line."""


@dataclass(frozen=True)
class CellResult:
    """What the finished rows of an expected cell of a round say: the
    prover's status and CPU time and the kind of its row in runs.tsv (a tied
    cell holds the status and the CPU time of the run it copied), and the
    outcome of its replay, with the winning tactic of a SUCCESS: the text of
    its result after the third word."""

    status: str
    cpu_seconds: float
    kind: str
    outcome: str
    tactic: str = ""


@dataclass
class PairedRun:
    """A complete result directory, read: its settings, its list, its arms
    in arm order, the rows of their problems.tsv and generation.tsv, the
    result of every expected cell (by its RUN_KEY), the last row of every
    cell of runs.tsv and the row of every expected compilation (by its
    REPLAY_KEY)."""

    out: Path
    manifest: dict
    prepare: list[str]
    goals: tuple[str, ...]
    arms: dict[str, Arm]
    problems: dict[str, dict[tuple[str, str], dict]]
    results: dict[tuple, CellResult]
    # The last row of every cell of runs.tsv (layout.last_runs).
    rows: dict[tuple, dict]
    replays: dict[tuple, dict]
    # The rows of each arm's generation.tsv, by (cell, goal).
    reasons: dict[str, dict[tuple[str, str], dict]]
    # The arms of the last rows of runs.tsv, by goal.
    run_arms: dict[str, set[str]]
    # The goals of the list, as a set.
    listed: frozenset[str] = field(init=False)
    # (arm, round) -> goal -> the (cell, prover, tactic) of each SUCCESS.
    successes: dict[tuple, dict[str, list[tuple[str, str, str]]]] = field(
        init=False, default_factory=dict)

    def __post_init__(self) -> None:
        self.listed = frozenset(self.goals)
        for key, result in sorted(self.results.items()):
            if result.outcome == SUCCESS:
                wins = self.successes.setdefault(key[:2], {}).setdefault(key[4], [])
                wins.append((key[2], key[3], result.tactic))

    @property
    def settings(self) -> dict:
        return self.manifest["settings"]

    @property
    def cells(self) -> list[str]:
        return self.settings["cells"]

    @property
    def provers(self) -> list[str]:
        return self.settings["provers"]

    @property
    def atp_time(self) -> float:
        return float(self.settings["atp_time"])

    @property
    def rounds(self) -> range:
        return range(1, layout.manifest_rounds(self.manifest) + 1)

    def generation(self, arm: str) -> dict:
        """The record of ARM's generation in the manifest."""
        return next(entry["generation"] for entry in self.manifest["arms"]
                    if entry["definition"]["name"] == arm)

    def problem_cells(self, arm: str, goal: str) -> set[str]:
        return {cell for cell in self.cells if (cell, goal) in self.problems[arm]}


def read_run(out: Path) -> PairedRun:
    """The results of the result directory OUT, read under a shared lock on
    it (paired_layout.reading), which must be consistent
    (paired_layout.inconsistency: the check the runner makes when it opens
    a directory) and complete (paired_layout.completeness): each read from
    the last row of its cell in runs.tsv and the finished row of its
    compilation in replays.tsv, both tables read once.  A replayed output's
    result is its .out file, and a replayed output without one is a
    NO_RESULT.  No file is hashed twice."""
    with layout.reading(out), layout.hashing_each_file_once():
        return _read_run(out)


def _read_run(out: Path) -> PairedRun:
    manifest = layout.read_manifest(out)
    tables = layout.read_tables(out)
    problem = layout.inconsistency(out, manifest, tables)
    if problem:
        raise LayoutError(problem)
    state = layout.completeness(out, manifest, tables)
    if not state.complete:
        details = layout.completeness_details(state, list_unfinished=True)
        raise IncompleteError(
            f"{out} is not complete: {'; '.join(details)}; the runner's command completes it")
    copy = out / layout.LIST_COPY
    prepare, goals = layout.read_list(copy)
    if layout.sha256_file(copy) != manifest["settings"]["list_sha256"]:
        raise LayoutError(
            f"{copy} is not the list the run was made from (its sha256 differs from the manifest's)")
    last = tables.last
    results: dict[tuple, CellResult] = {}
    replays: dict[tuple, dict] = {}
    for replay in layout.expected_replays(out, manifest):
        replays[replay.key] = tables.replays[replay.key]
        for key in replay.inputs:
            row = last[key]
            outcome, tactic = NOT_REPLAYED, ""
            if row["status"] in replay.statuses:
                path = layout.result_path(out, key[0], key[1], key[3], key[2], key[4])
                outcome, tactic = layout.parse_result(path) if path.is_file() else (NO_RESULT, "")
            results[key] = CellResult(row["status"], float(row["cpu_seconds"]), row["kind"], outcome, tactic)
    run_arms: dict[str, set[str]] = {}
    for key in last:
        run_arms.setdefault(key[4], set()).add(key[0])
    arms = {arm.name: arm for arm in layout.manifest_arms(manifest)}
    return PairedRun(
        out, manifest, prepare, tuple(goals), arms,
        {name: {(row["cell"], row["goal"]): row for row in layout.read_problems(out, name)} for name in arms},
        results, last, replays, {name: layout.read_generation(out, name) for name in arms}, run_arms,
    )


def row_invocations(run: PairedRun) -> list[int]:
    """The invocations, by their index in the manifest's invocations, that
    wrote the rows the summary reads, sorted: the last row of every expected
    cell, among them the source of every tied one, and the row of every
    expected compilation."""
    return sorted({layout.invocation_of(run.rows[key]) for key in run.results}
                  | {layout.invocation_of(row) for row in run.replays.values()})


def arm_invocations(run: PairedRun, arm: str) -> tuple[list[int], list[int]]:
    """The invocations whose rows the summary reads for ARM, sorted: those
    that ran the prover runs of its expected cells (layout.run_invocation, a
    tied cell's by its source's row), and those that wrote the rows of its
    expected compilations (layout.invocation_of)."""
    runs = {layout.run_invocation(run.rows[key], run.rows) for key in run.results if key[0] == arm}
    replays = {layout.invocation_of(row) for key, row in run.replays.items() if key[0] == arm}
    return sorted(runs), sorted(replays)


def unpaired_in_time(run: PairedRun, first: str, *others: str) -> tuple[int, int]:
    """The cells of the goals of the list, by round, cell, prover and goal,
    that every arm of FIRST and OTHERS has and whose prover runs were not
    all made by one invocation (layout.same_invocation), and the number of
    cells every one of those arms has."""
    shared = [key for key in run.results if key[0] == first and key[4] in run.listed
              and all((arm, *key[1:]) in run.results for arm in others)]
    apart = sum(not all(layout.same_invocation(run.rows[key], run.rows[(arm, *key[1:])], run.rows)
                        for arm in others)
                for key in shared)
    return apart, len(shared)


def time_caveat(run: PairedRun, arms: list[str], label=str) -> str:
    """Whether the cells that every arm of ARMS has were run in one
    invocation (unpaired_in_time), as the sentences of the section Run of a
    summary, each arm named by LABEL."""
    apart, shared = unpaired_in_time(run, *arms)
    names = [f"`{label(arm)}`" for arm in arms]
    if len(arms) == 2:
        having, which, invocations = f"both {names[0]} and {names[1]}", f"the pair {names[0]} and {names[1]}", "two"
    else:
        having, which, invocations = f"all the arms {' '.join(names)}", f"the arms {' '.join(names)}", "several"
    if not apart:
        return f"Every cell of {which} was run in one invocation."
    return (f"{apart} of the {shared} cells of goals of the list that {having} have, by round, cell, prover "
            f"and goal, were run by {invocations} invocations, a tied cell counting by the run it copied. Such "
            "cells are not paired in time: this matters for the cost and for the results near the time limit, "
            "not for the ties, which are exact by bytes.")


def stable_rounds(run: PairedRun, subject: str) -> str:
    """What a stable difference is with the rounds of RUN, a sentence of
    the section Run of a summary whose stable differences are SUBJECT: with
    a number of rounds other than DECISION_ROUNDS, they are not those of
    the decision rule."""
    rounds = len(run.rounds)
    return (f"{subject} is a goal reconstructed in all {rounds} rounds of one arm and in none of the other; "
            f"the decision rule takes {DECISION_ROUNDS} paired rounds ({DECISION_ROUNDS}/{DECISION_ROUNDS} "
            f"against 0/{DECISION_ROUNDS}) and reruns its intermittent differences in one additional block of "
            f"{DECISION_ROUNDS} rounds, run in a new output directory with the two arms (the runner refuses "
            "to raise `--rounds` for some of a directory's arms) and read on its own, "
            + ("so these are its stable differences." if rounds == DECISION_ROUNDS
               else f"so with {rounds} rounds these are not its stable differences."))


def frozen_differences(run: PairedRun) -> list[tuple[str, str, str]]:
    """The settings of the run that differ from those of the frozen
    configuration, layout.CELLS_ENV: of its cells, provers, ATP time limit
    and rounds, each as (the name in cells.env, the run's value, the value
    of cells.env), the cells and provers in their order."""
    frozen = layout.load_cells_env(layout.CELLS_ENV)
    settings = [
        ("CELLS", " ".join(run.cells), " ".join(frozen["CELLS"].split())),
        ("PROVERS", " ".join(run.provers), " ".join(frozen["PROVERS"].split())),
        ("ATP_TIME", str(run.settings["atp_time"]), str(int(frozen["ATP_TIME"]))),
        ("ROUNDS", str(len(run.rounds)), str(int(frozen["ROUNDS"]))),
    ]
    return [setting for setting in settings if setting[1] != setting[2]]


def generation_reason(run: PairedRun, arm: str, cell: str, goal: str) -> tuple[str, str]:
    """The reason and the notice of ARM's generation.tsv for GOAL at CELL,
    layout.NONE for both when the table has no such row."""
    row = run.reasons[arm].get((cell, goal))
    return (row["reason"], row["notice"]) if row else (layout.NONE, layout.NONE)


def reason_counts(run: PairedRun, arm: str) -> dict[str, Counter]:
    """The goals of the list counted by the reason of ARM's generation.tsv,
    for each cell of the run."""
    return {cell: Counter(generation_reason(run, arm, cell, goal)[0] for goal in run.goals)
            for cell in run.cells}


def translation_errors(run: PairedRun, arm: str) -> list[tuple[str, str, str]]:
    """The (goal, cell, notice) of the goals of the list at whose cell ARM's
    generation.tsv gives the reason layout.TRANSLATION_ERROR, in the order of
    the list and of the cells."""
    return [(goal, cell, notice) for goal in run.goals for cell in run.cells
            for reason, notice in [generation_reason(run, arm, cell, goal)]
            if reason == layout.TRANSLATION_ERROR]


def missing_reasons(run: PairedRun, arm: str, goal: str,
                    cells: list[str] | None = None) -> list[tuple[str, str, list[str]]]:
    """Why ARM has no problem of GOAL at the cells (of CELLS, by default
    every cell of the run) without one: (reason, notice, cells) from its
    generation.tsv, one per reason and notice, in the order of their first
    cell."""
    found: dict[tuple[str, str], list[str]] = {}
    for cell in cells if cells is not None else run.cells:
        if (cell, goal) not in run.problems[arm]:
            found.setdefault(generation_reason(run, arm, cell, goal), []).append(cell)
    return [(reason, notice, where) for (reason, notice), where in found.items()]


def reconstructed(run: PairedRun, arm: str, round_number: int, cells: list[str] | None = None,
                  provers: list[str] | None = None) -> set[str]:
    """The endpoint's numerator: the goals of the list that ARM reconstructs
    in the round, those with a SUCCESS among the outputs of every cell (or
    of CELLS) and every prover (or of PROVERS) of the run.  Only every cell
    and every prover give the endpoint; a restriction gives a diagnostic or,
    by cell, the endpoint by premise count."""
    return {
        goal for goal, wins in run.successes.get((arm, round_number), {}).items()
        if goal in run.listed and any(
            (cells is None or cell in cells) and (provers is None or prover in provers)
            for cell, prover, _ in wins)
    }


def round_patterns(run: PairedRun, arm: str, goals, cells: list[str] | None = None,
                   provers: list[str] | None = None) -> dict[str, tuple[bool, ...]]:
    """For each of GOALS, whether ARM reconstructs it in each round, round 1
    first (reconstructed, with the same restrictions)."""
    hits = [reconstructed(run, arm, r, cells, provers) for r in run.rounds]
    return {goal: tuple(goal in found for found in hits) for goal in goals}


def pattern_text(pattern: tuple[bool, ...]) -> str:
    """A goal's rounds as 1 (reconstructed) and 0, round 1 first."""
    return "".join("1" if hit else "0" for hit in pattern)


@dataclass
class Comparison:
    """Goals of a candidate against a control, sorted: stable gains, stable
    losses, and the other goals whose rounds differ, with the control's and
    the candidate's pattern_text."""

    gains: list[str]
    losses: list[str]
    intermittent: list[tuple[str, str, str]]

    @property
    def differing(self) -> set[str]:
        """The goals whose rounds differ between the two arms."""
        return {*self.gains, *self.losses, *(goal for goal, _, _ in self.intermittent)}


def stable_difference(before: tuple[bool, ...], after: tuple[bool, ...]) -> str | None:
    """The stable difference of a goal whose rounds are BEFORE in a control
    and AFTER in a candidate (round_patterns): GAIN when the candidate
    reconstructs it in every round and the control in none, LOSS the
    reverse, whatever the number of rounds; None otherwise."""
    if all(after) and not any(before):
        return GAIN
    if all(before) and not any(after):
        return LOSS
    return None


def compare(run: PairedRun, control: str, candidate: str, goals, cells: list[str] | None = None,
            provers: list[str] | None = None) -> Comparison:
    """CANDIDATE against CONTROL on GOALS: the stable gains and losses
    (stable_difference) and the other goals whose rounds differ."""
    return compare_patterns(round_patterns(run, control, goals, cells, provers),
                            round_patterns(run, candidate, goals, cells, provers), goals)


def compare_patterns(by_control: dict[str, tuple[bool, ...]], by_candidate: dict[str, tuple[bool, ...]],
                     goals) -> Comparison:
    """compare on the rounds of GOALS already taken, BY_CONTROL in the
    control and BY_CANDIDATE in the candidate."""
    result = Comparison([], [], [])
    for goal in sorted(goals):
        before, after = by_control[goal], by_candidate[goal]
        difference = stable_difference(before, after)
        if difference == GAIN:
            result.gains.append(goal)
        elif difference == LOSS:
            result.losses.append(goal)
        elif before != after:
            result.intermittent.append((goal, pattern_text(before), pattern_text(after)))
    return result


def unpaired(run: PairedRun, control: str, candidate: str) -> list[str]:
    """The goals of the list, in its order, with a problem in some cell in
    one arm of the pair and in no cell in the other."""
    return [goal for goal in run.goals
            if bool(run.problem_cells(control, goal)) != bool(run.problem_cells(candidate, goal))]


def paired_goals(run: PairedRun, control: str, candidate: str) -> list[str]:
    """The goals of the list that the comparisons of the pair count: all but
    the unpaired ones, so those with a problem in both arms, in some cell,
    and those with a problem in neither."""
    left_out = set(unpaired(run, control, candidate))
    return [goal for goal in run.goals if goal not in left_out]


def differing_cells(run: PairedRun, control: str, candidate: str) -> list[tuple[str, list[str], list[str]]]:
    """The goals of the list with a problem in both arms of the pair but not
    in the same cells, in its order, with the cells that only the control
    has and those that only the candidate has."""
    found = []
    for goal in run.goals:
        before, after = run.problem_cells(control, goal), run.problem_cells(candidate, goal)
        if before and after and before != after:
            found.append((goal, [c for c in run.cells if c in before - after],
                          [c for c in run.cells if c in after - before]))
    return found


def extra_goals(run: PairedRun) -> list[tuple[str, list[str], list[str]]]:
    """The goals the list does not name that have a problem (problems.tsv)
    or a prover row (runs.tsv) in the directory, sorted, with the arms that
    have them in arm order.  A result is read only for an expected cell,
    which has a problem, so a goal with a result is among them."""
    with_problems = {arm: {goal for _, goal in rows} for arm, rows in run.problems.items()}
    names = sorted(set().union(*with_problems.values(), run.run_arms) - run.listed)
    return [
        (goal, [arm for arm in run.arms if goal in with_problems[arm]],
         [arm for arm in run.arms if arm in run.run_arms.get(goal, ())])
        for goal in names
    ]


def tied(run: PairedRun, first: str, second: str, cell: str, goal: str) -> bool | None:
    """Whether the problems of GOAL at CELL of the arms FIRST and SECOND are
    byte-identical, by sha256; None when one of the arms has no such
    problem."""
    problems = [run.problems[arm].get((cell, goal)) for arm in (first, second)]
    if None in problems:
        return None
    return problems[0]["sha256"] == problems[1]["sha256"]


@dataclass
class Affected:
    """The affected subset of a pair, in the order of the list, and the
    byte-identical cells among the cells both arms have."""

    goals: list[str]
    identical: int
    shared: int


def affected(run: PairedRun, control: str, candidate: str, cells: list[str] | None = None) -> Affected:
    """The paired goals with at least one cell (of CELLS, by default every
    cell of the run) whose problem differs between the two arms: by sha256,
    or present in one arm only.  The cells counted are those of the goals
    of the list."""
    goals, identical, shared = [], 0, 0
    for goal in paired_goals(run, control, candidate):
        differs = False
        for cell in cells if cells is not None else run.cells:
            same = tied(run, control, candidate, cell, goal)
            if same is not None:
                shared += 1
                identical += same
                differs = differs or not same
            elif any((cell, goal) in run.problems[arm] for arm in (control, candidate)):
                differs = True
        if differs:
            goals.append(goal)
    return Affected(goals, identical, shared)


def status_counts(run: PairedRun) -> dict[tuple, Counter]:
    """The ATP statuses of the outputs of the goals of the list, counted by
    (arm, round, cell, prover): the first SZS status of each output, or
    layout.NO_STATUS; a tied cell's is that of the run it copied."""
    counts: dict[tuple, Counter] = {}
    for key, result in run.results.items():
        if key[4] in run.listed:
            counts.setdefault(key[:4], Counter())[result.status] += 1
    return counts


def goals_without_problem(run: PairedRun, arm: str, cell: str) -> int:
    """The goals of the list without a problem of ARM in CELL, on which no
    prover ran."""
    return sum((cell, goal) not in run.problems[arm] for goal in run.goals)


@dataclass(frozen=True)
class Attempts:
    """The replays of an arm and a round for the goals of the list: the
    outputs whose status the arm's plugin replays, each attempted once by a
    finished compilation, by result; and the ContradictoryAxioms outputs
    left unreplayed, which only a legacy plugin leaves."""

    success: int
    failure: int
    no_result: int
    unreplayed_contradictory: int

    @property
    def replays(self) -> int:
        return self.success + self.failure + self.no_result

    @property
    def rate(self) -> float | None:
        """The SUCCESS results over the replays; None without a replay."""
        return self.success / self.replays if self.replays else None


def attempts(run: PairedRun, arm: str, round_number: int) -> Attempts:
    outcomes: Counter = Counter()
    unreplayed = 0
    for key, result in run.results.items():
        if key[:2] == (arm, round_number) and key[4] in run.listed:
            outcomes[result.outcome] += 1
            unreplayed += result.outcome == NOT_REPLAYED and result.status == layout.CONTRADICTORY_AXIOMS
    return Attempts(outcomes[SUCCESS], outcomes[FAILURE], outcomes[NO_RESULT], unreplayed)


def light_provers(run: PairedRun) -> list[str] | None:
    """PROVERS_LIGHT of cells.env when the provers of the run properly
    include them, for the endpoint with those provers only, a diagnostic;
    None otherwise."""
    light = layout.load_cells_env(layout.CELLS_ENV)["PROVERS_LIGHT"].split()
    return light if set(light) < set(run.provers) else None


@dataclass(frozen=True)
class CappedTime:
    """The aggregate capped time of an arm and a round, in CPU seconds, by
    part; generation is None for an arm whose problems were made elsewhere."""

    generation: float | None
    atp: float
    replay: float

    @property
    def total(self) -> float | None:
        return None if self.generation is None else math.fsum((self.generation, self.atp, self.replay))


def capped_time(run: PairedRun, arm: str, round_number: int) -> CappedTime:
    """The CPU time of ARM's generation, plus that of every scheduled prover
    run of the round capped at the ATP limit (every goal of the list, cell
    and prover of the run; a goal without a problem in a cell is charged the
    limit for each prover, a tied cell the time of the run it copied, which
    its row holds), plus that of the round's compilations in reconstr
    mode."""
    limit = run.atp_time
    atp = math.fsum(
        min(run.results[(arm, round_number, cell, prover, goal)].cpu_seconds, limit)
        if (cell, goal) in run.problems[arm] else limit
        for goal in run.goals for cell in run.cells for prover in run.provers
    )
    replay = math.fsum(float(row["cpu_seconds"]) for key, row in run.replays.items()
                       if key[:2] == (arm, round_number))
    return CappedTime(run.generation(arm)["cpu_seconds"], atp, replay)


def cost_caveat(arm: Arm) -> str:
    """Why the total capped time of ARM cannot be compared with another
    arm's, as a phrase; empty when it can."""
    if arm.external:
        return "has no generation of its own (its problems were made elsewhere), so no total"
    if arm.legacy:
        return "has a generation time that covers every cell its hook writes, not only the cells of the run"
    return ""


def cost_differences(run: PairedRun, control: str, candidate: str) -> list[float] | None:
    """The total capped time of CANDIDATE minus that of CONTROL in each
    round, which the cost rule compares; None when an arm of the pair has a
    cost_caveat."""
    if cost_caveat(run.arms[control]) or cost_caveat(run.arms[candidate]):
        return None
    return [capped_time(run, candidate, r).total - capped_time(run, control, r).total for r in run.rounds]


def has_dep_marker(tactic: str) -> bool:
    """Whether TACTIC, a winning tactic as a Success result writes it, has a
    marker of dependent elimination: "dep: on" among its options."""
    words = tactic.split()
    return any(word == "dep:" and value == "on" for word, value in zip(words, words[1:]))


def dep_only(run: PairedRun, arm: str, round_number: int) -> set[str]:
    """The goals of the endpoint of ARM in the round whose every SUCCESS in
    the round has a tactic with a marker of dependent elimination."""
    return {
        goal for goal, wins in run.successes.get((arm, round_number), {}).items()
        if goal in run.listed and all(has_dep_marker(tactic) for _, _, tactic in wins)
    }


def table(header: list[str], rows: list[list], align: str = "l") -> str:
    """A Markdown table, column i aligned left or right as ALIGN[i] is l or
    r; the columns after ALIGN are aligned right.  A | in a value, such as
    one of a preamble, is escaped."""
    align = align.ljust(len(header), "r")
    lines = ["| " + " | ".join(header) + " |",
             "|" + "|".join(":---" if a == "l" else "---:" for a in align) + "|"]
    lines += ["| " + " | ".join(str(value).replace("|", "\\|") for value in row) + " |" for row in rows]
    return "\n".join(lines)


def goal_list(goals: list[str]) -> str:
    return ", ".join(f"`{goal}`" for goal in goals) if goals else "none"


def number(value: float) -> str:
    return str(int(value)) if float(value).is_integer() else f"{value:.1f}"


def list_file(run: PairedRun) -> str:
    """Whether the list the run was made from is a tracked, unmodified
    file of eval/frozen, by its name only, as the manifest records it."""
    recorded = run.manifest["list"]
    path = Path(recorded["path"])
    frozen = path.parent.parts[-2:] == ("eval", "frozen")
    if not frozen:
        return f"**not a frozen list**: `{path.name}` is not a file of `eval/frozen`."
    if not recorded["tracked_unmodified"]:
        return (f"**not a frozen list**: `{path.name}` of `eval/frozen` was untracked or modified when "
                "the run began.")
    return f"the file `{path.name}` of `eval/frozen`, tracked and unmodified when the run began."


def frozen_configuration(run: PairedRun) -> str:
    differences = frozen_differences(run)
    if not differences:
        return ("- Frozen configuration: the cells, provers, ATP limit and rounds are those of "
                "`eval/frozen/cells.env`.")
    return ("- **Not the frozen configuration** of `eval/frozen/cells.env`: " + "; ".join(
        f"`{name}` is `{value}` here, `{frozen}` there" for name, value, frozen in differences) + ".")


def libraries(run: PairedRun) -> str:
    packages = run.manifest["packages"]
    if packages is None:
        return ("- Libraries: not recorded, since the runner found no readable "
                "`.opam-switch/switch-state` in the opam switch of its `rocq`.")
    found = layout.library_packages(packages)
    return ("- Libraries, the `rocq-*` and `coq-*` packages of the opam switch of the runner's `rocq`, "
            "to which the directory is bound: "
            + (", ".join(f"`{name}` {found[name]}" for name in sorted(found)) or "none") + ".")


def run_lines(run: PairedRun, directory: str, rounds: str) -> str:
    """The lines of the section "Run" of a summary of RUN, read from
    DIRECTORY as given on the command line, that every summary shares: the
    directory, the list, the cells and provers, the rounds, followed by
    ROUNDS, what they mean to the summary, the frozen configuration and the
    libraries."""
    settings = run.settings
    return "\n".join([
        f"- Directory: `{directory}`, as given on the command line.",
        f"- List: {len(run.goals)} goals (`list.txt`, sha256 `{settings['list_sha256'][:12]}`), "
        f"prepared by `{' '.join(run.prepare)}`; {list_file(run)}",
        f"- Cells: {' '.join(f'`{c}`' for c in run.cells)}; provers: "
        f"{' '.join(f'`{p}`' for p in run.provers)}; ATP limit {number(run.atp_time)} s; "
        f"mode `{settings['mode']}`.",
        f"- Rounds: {len(run.rounds)}. {rounds}",
        frozen_configuration(run),
        libraries(run),
    ])
