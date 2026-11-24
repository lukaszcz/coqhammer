"""The goal-level results of a complete result directory of the paired runner,
read through paired_layout.py, and the terms computed from them that every
summary of such a directory shares: the endpoint, the comparison of a
control and a candidate arm, the unpaired and extra goals, the affected
subset, the ATP statuses, the reconstruction attempts, the capped time and
the marker of dependent elimination.
summarize-paired.py prints them; eval/README.md ("Summarizing a paired run")
defines them."""

from __future__ import annotations

import math
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

import paired_layout as layout
from paired_layout import Arm, LayoutError

# The outcomes of the replay of a cell's output.
SUCCESS = "Success"
FAILURE = "Failure"
# Replayed by a finished compilation, without a result: the plugin raised.
NO_RESULT = "no_result"
# An output whose status the arm's plugin does not replay.
NOT_REPLAYED = "not_replayed"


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
    in arm order, the rows of their problems.tsv, the result of every
    expected cell (by its RUN_KEY) and the row of every expected
    compilation (by its REPLAY_KEY)."""

    out: Path
    manifest: dict
    prepare: list[str]
    goals: tuple[str, ...]
    arms: dict[str, Arm]
    problems: dict[str, dict[tuple[str, str], dict]]
    results: dict[tuple, CellResult]
    replays: dict[tuple, dict]
    # The arms of the last rows of runs.tsv, by goal.
    run_arms: dict[str, set[str]]
    # The goals of the list, as a set.
    listed: frozenset[str] = field(init=False)
    # (arm, round) -> goal -> the (cell, prover, tactic) of each SUCCESS.
    successes: dict[tuple, dict[str, list[tuple[str, str, str]]]] = field(init=False, default_factory=dict)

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


def parse_result(text: str) -> tuple[str, str]:
    """The outcome and the tactic of a result the hook wrote, "Success <goal>
    <prover>-<cell> <tactic>" or "Failure <goal> <prover>-<cell>": a result
    reconstructs when its first word is Success."""
    words = text.split(None, 3)
    if words[:1] == [SUCCESS]:
        return SUCCESS, words[3].strip() if len(words) > 3 else ""
    return FAILURE, ""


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
    problem = layout.inconsistency(out, manifest, tables.last)
    if problem:
        raise LayoutError(problem)
    state = layout.completeness(out, manifest, tables)
    if not state.complete:
        details = layout.completeness_details(state, list_unfinished=True)
        raise IncompleteError(f"{out} is not complete: {'; '.join(details)}; the runner's command completes it")
    copy = out / layout.LIST_COPY
    prepare, goals = layout.read_list(copy)
    if layout.sha256_file(copy) != manifest["settings"]["list_sha256"]:
        raise LayoutError(f"{copy} is not the list the run was made from (its sha256 differs from the manifest's)")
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
                outcome, tactic = parse_result(path.read_text(errors="replace")) if path.is_file() \
                    else (NO_RESULT, "")
            results[key] = CellResult(row["status"], float(row["cpu_seconds"]), row["kind"], outcome, tactic)
    run_arms: dict[str, set[str]] = {}
    for key in last:
        run_arms.setdefault(key[4], set()).add(key[0])
    arms = {arm.name: arm for arm in layout.manifest_arms(manifest)}
    return PairedRun(
        out, manifest, prepare, tuple(goals), arms,
        {name: {(row["cell"], row["goal"]): row for row in layout.read_problems(out, name)} for name in arms},
        results, replays, run_arms,
    )


def reconstructed(run: PairedRun, arm: str, round_number: int, cells: list[str] | None = None,
                  provers: list[str] | None = None) -> set[str]:
    """The endpoint's numerator: the goals of the list that ARM reconstructs
    in the round, those with a SUCCESS among the outputs of every cell (or
    of CELLS) and every prover (or of PROVERS) of the run.  Only every cell
    and every prover give the endpoint; a restriction gives a diagnostic or,
    by cell, the endpoint by premise count."""
    return {
        goal for goal, wins in run.successes.get((arm, round_number), {}).items()
        if goal in run.listed and any((cells is None or cell in cells) and (provers is None or prover in provers)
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


def compare(run: PairedRun, control: str, candidate: str, goals, cells: list[str] | None = None,
            provers: list[str] | None = None) -> Comparison:
    """CANDIDATE against CONTROL on GOALS: a stable gain is reconstructed in
    every round of the candidate and in no round of the control, a stable
    loss the reverse, whatever the number of rounds."""
    by_control = round_patterns(run, control, goals, cells, provers)
    by_candidate = round_patterns(run, candidate, goals, cells, provers)
    result = Comparison([], [], [])
    for goal in sorted(goals):
        before, after = by_control[goal], by_candidate[goal]
        if all(after) and not any(before):
            result.gains.append(goal)
        elif all(before) and not any(after):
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


@dataclass
class Affected:
    """The affected subset of a pair, in the order of the list, and the
    byte-identical cells among the cells both arms have."""

    goals: list[str]
    identical: int
    shared: int


def affected(run: PairedRun, control: str, candidate: str) -> Affected:
    """The paired goals with at least one cell whose problem differs between
    the two arms: by sha256, or present in one arm only.  The cells counted
    are those of the goals of the list."""
    goals, identical, shared = [], 0, 0
    for goal in paired_goals(run, control, candidate):
        differs = False
        for cell in run.cells:
            before = run.problems[control].get((cell, goal))
            after = run.problems[candidate].get((cell, goal))
            if before is not None and after is not None:
                shared += 1
                same = before["sha256"] == after["sha256"]
                identical += same
                differs = differs or not same
            elif before is not None or after is not None:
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
    marker of dependent elimination: "dep: on" among the options of a
    tactic of it, or a step "sdepinvert <h>", which the batch of directed
    inversion writes before the tactic it runs, steps and tactic separated
    by "; " (directed_batch in src/plugin/hammer_main.ml)."""
    for part in tactic.split(";"):
        words = part.split()
        if words[:1] == ["sdepinvert"] or any(
            word == "dep:" and value == "on" for word, value in zip(words, words[1:])
        ):
            return True
    return False


def dep_only(run: PairedRun, arm: str, round_number: int) -> set[str]:
    """The goals of the endpoint of ARM in the round whose every SUCCESS in
    the round has a tactic with a marker of dependent elimination."""
    return {
        goal for goal, wins in run.successes.get((arm, round_number), {}).items()
        if goal in run.listed and all(has_dep_marker(tactic) for _, _, tactic in wins)
    }
