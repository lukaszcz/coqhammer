"""The terms in which a run by kind of guard is read, computed from a complete
result directory of the paired runner (paired_summary.read_run).

The arms are those of the omission of the outer guards of the inversion
axioms, by kind: sound, with every guard; null, sound with the outer guards
of each inversion axiom in reverse order; all, with every outer guard
omitted; visible, with the guards of the kinds data and expanded omitted;
keep-K for each kind K, with every outer guard omitted but those of kind K;
and, optionally, core, the plugin's own omission.  A goal is reconstructed
in an arm and a round as in the endpoint of summarize-paired.py
(paired_summary.reconstructed): at least one output of an allowed cell
reconstructs it.  Two arms compared in a scope take the replay outcome of a
round at a cell where their problems of the goal are byte-identical as
common to both (common).  A goal counts for a reading only when it is
paired in the arms the reading compares (paired_summary.paired_goals).
eval/README.md ("Reading a run by kind of guard") defines the terms."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

import inversions
import paired_layout as layout
import paired_summary as summary
from paired_layout import LayoutError
from prover_core import CoreError, read_core

KINDS = ("sort", "product", "tyvar", "data", "opaque", "expanded")
SOUND = "sound"
NULL = "null"
ALL = "all"
VISIBLE = "visible"
CORE = "core"
# The kinds whose guards visible holds.
VISIBLE_HOLDS = ("sort", "product", "tyvar", "opaque")


def keep(kind: str) -> str:
    return f"keep-{kind}"


KIND_ARMS = (SOUND, NULL, ALL, VISIBLE, *map(keep, KINDS))


def require_arms(run: summary.PairedRun, names) -> None:
    """LayoutError, naming the arms of NAMES that RUN lacks, unless it has
    them all."""
    missing = [name for name in names if name not in run.arms]
    if missing:
        raise LayoutError(f"{run.out} lacks the arms {' '.join(missing)}: its arms are {' '.join(run.arms)}")


def holding(kind: str) -> list[str]:
    """The arms that hold the guards of KIND."""
    return [SOUND, NULL, keep(kind)] + ([VISIBLE] if kind in VISIBLE_HOLDS else [])


def lacking(run: summary.PairedRun, kind: str) -> list[str]:
    """The arms of RUN that lack the guards of KIND."""
    return ([ALL] + ([CORE] if CORE in run.arms else [])
            + [keep(other) for other in KINDS if other != kind]
            + ([] if kind in VISIBLE_HOLDS else [VISIBLE]))


def reading_arms(run: summary.PairedRun) -> list[str]:
    """The arms of RUN that the reading of every kind compares, those that
    hold its guards and those that lack them: every arm by kind, and core
    when RUN has it."""
    return [*KIND_ARMS, *([CORE] if CORE in run.arms else [])]


def paired_in(run: summary.PairedRun, arms: list[str]) -> set[str]:
    """The goals of the list paired in every two arms of ARMS
    (paired_summary.paired_goals): with a problem in every one of them, in
    some cell, or in none."""
    first, *others = arms
    return set(run.goals).intersection(*(summary.paired_goals(run, first, arm) for arm in others))


def scopes(run: summary.PairedRun) -> list[list[str] | None]:
    """The scopes of a reading: every cell (None), then each premise count
    alone."""
    return [None, *([cell] for cell in run.cells)]


def every(pattern: tuple[bool, ...]) -> bool:
    return all(pattern)


def never(pattern: tuple[bool, ...]) -> bool:
    return not any(pattern)


def majority(pattern: tuple[bool, ...]) -> bool:
    return 2 * sum(pattern) > len(pattern)


def minority(pattern: tuple[bool, ...]) -> bool:
    return 2 * sum(pattern) < len(pattern)


Patterns = dict[str, dict[str, tuple[bool, ...]]]


def patterns(run: summary.PairedRun, cells: list[str] | None) -> Patterns:
    """For every arm and goal of the list, whether the arm reconstructs the
    goal in each round, with the outputs of CELLS (None: every cell)."""
    return {arm: summary.round_patterns(run, arm, run.goals, cells) for arm in run.arms}


def tied(run: summary.PairedRun, first: str, second: str, cell: str, goal: str) -> bool:
    """Whether the problems of GOAL at CELL of the arms FIRST and SECOND are
    byte-identical: both present, with the same sha256."""
    problems = [run.problems[arm].get((cell, goal)) for arm in (first, second)]
    return None not in problems and problems[0]["sha256"] == problems[1]["sha256"]


def common(run: summary.PairedRun, first: str, second: str, cells: list[str] | None) -> Patterns:
    """The rounds of the arms FIRST and SECOND compared in the scope CELLS
    (None: every cell): for every goal of the list, whether each arm
    reconstructs it in each round at some cell of the scope, where at a cell
    whose problems of the goal are tied in the two arms the replay outcome
    of a round is common to both, a success when either arm reconstructs it
    there.  A prover output at a tied cell is a copy of the other arm's
    (paired_eval.Run.tie), but its replays are compiled in each arm
    (paired_layout.expected_replays), and a replay can time out in one arm
    and not in the other; so the rounds of the two arms differ only through
    the cells whose problems differ."""
    arms = (first, second)
    by_cell = {cell: {arm: summary.round_patterns(run, arm, run.goals, [cell]) for arm in arms}
               for cell in (cells if cells is not None else run.cells)}
    found: Patterns = {arm: {} for arm in arms}
    for goal in run.goals:
        same = {cell for cell in by_cell if tied(run, first, second, cell, goal)}
        for arm in arms:
            found[arm][goal] = tuple(
                any(by[arm][goal][i] or (cell in same and any(by[other][goal][i] for other in arms))
                    for cell, by in by_cell.items())
                for i in range(len(run.rounds)))
    return found


def sound_and_core(run: summary.PairedRun, cells: list[str] | None) -> Patterns:
    """The rounds of sound and core compared as a pair in the scope CELLS
    (common), the same for every kind; none when RUN has no core."""
    return common(run, SOUND, CORE, cells) if CORE in run.arms else {}


def reading(run: summary.PairedRun, found: Patterns, shared: Patterns, kind: str,
            cells: list[str] | None) -> Patterns:
    """The rounds in which the terms of KIND are read in the scope CELLS:
    those of FOUND (patterns), but for all and keep-KIND compared as a pair
    (common), and sound and core as SHARED gives them (sound_and_core)."""
    read = {**found, **shared}
    read.update(common(run, ALL, keep(kind), cells))
    return read


def null_against_sound(run: summary.PairedRun, cells: list[str] | None) -> tuple[summary.Comparison, Patterns]:
    """null against sound in the scope CELLS (None: every cell), among the
    goals paired in the two arms, with their rounds compared as a pair
    (common); and those rounds."""
    paired = paired_in(run, [SOUND, NULL])
    rounds = common(run, SOUND, NULL, cells)
    goals = [goal for goal in run.goals if goal in paired]
    return summary.compare_patterns(rounds[SOUND], rounds[NULL], goals), rounds


def gained(found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is gained by omitting KIND: a stable gain of all against
    keep-KIND (paired_summary.stable_difference), reconstructed in every
    round under all and in no round under keep-KIND."""
    return summary.stable_difference(found[keep(kind)][goal], found[ALL][goal]) == summary.GAIN


def kept(found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is on the side of keeping KIND: a stable loss of all against
    keep-KIND, reconstructed in every round under keep-KIND and in no round
    under all."""
    return summary.stable_difference(found[keep(kind)][goal], found[ALL][goal]) == summary.LOSS


def follows(run: summary.PairedRun, found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is reconstructed in every round of every arm that holds the
    guards of KIND and in no round of any arm that lacks them, in the rounds
    FOUND (reading)."""
    return (all(every(found[arm][goal]) for arm in holding(kind))
            and all(never(found[arm][goal]) for arm in lacking(run, kind)))


def toward_following(run: summary.PairedRun, found: Patterns, kind: str, goal: str) -> bool:
    """GOAL does not follow KIND, and is reconstructed in a majority of the
    rounds of every arm that holds its guards and in a minority of the rounds
    of every arm that lacks them, in the rounds FOUND (reading)."""
    return (not follows(run, found, kind, goal)
            and all(majority(found[arm][goal]) for arm in holding(kind))
            and all(minority(found[arm][goal]) for arm in lacking(run, kind)))


def toward_gain(found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is not gained by omitting KIND, and is reconstructed in a
    majority of the rounds under all and in a minority under keep-KIND."""
    return (not gained(found, kind, goal)
            and majority(found[ALL][goal]) and minority(found[keep(kind)][goal]))


@dataclass
class Attribution:
    """Whether a goal's stable difference between two arms is attributed:
    some output that reconstructs it in the winning arm, in some round and
    allowed cell, cites an inversion axiom that the two arms' problems of
    that cell state differently (inversions.compare).  The cores are read
    by prover_core.read_core; an output whose core cannot be read cites
    nothing, and is kept in UNREADABLE with the reason.  When the other arm
    has no problem of the goal at the output's cell there is no pair of
    problems to compare and the output attributes nothing; such an output
    that cites an inversion axiom, of a goal that outputs finds not
    attributed, is kept in UNPAIRED as (winning arm, other arm, cell,
    goal)."""

    run: summary.PairedRun
    unreadable: dict[tuple, str] = field(default_factory=dict)
    unpaired: set[tuple] = field(default_factory=set)
    _cited: dict[tuple, set[str]] = field(default_factory=dict)
    _differing: dict[tuple, set[str] | None] = field(default_factory=dict)

    def cited(self, key: tuple) -> set[str]:
        """The inversion axioms that the output of the expected cell KEY
        cites."""
        if key not in self._cited:
            row = self.run.rows[key]
            path = layout.stored_output(self.run.out, row)
            try:
                names = read_core(key[3], path, row["output_sha256"], row["status"])
            except CoreError as error:
                self.unreadable[key] = str(error)
                names = []
            self._cited[key] = {name for name in names if name.startswith(inversions.INVERSION_PREFIX)}
        return self._cited[key]

    def axioms(self, arm: str, cell: str, goal: str) -> dict[str, list[str]]:
        return inversions.read_axioms(layout.problems_dir(self.run.out, arm, cell) / f"{goal}.p")

    def differing(self, first: str, second: str, cell: str, goal: str) -> set[str] | None:
        """The inversion axioms that the problems of GOAL at CELL of the arms
        FIRST and SECOND state differently; None when one of them has no
        such problem."""
        key = (frozenset((first, second)), cell, goal)
        if key not in self._differing:
            arms = (first, second)
            if all((cell, goal) in self.run.problems[arm] for arm in arms):
                comparison = inversions.compare(*(self.axioms(arm, cell, goal) for arm in arms))
                self._differing[key] = {difference.name for difference in comparison.differences}
            else:
                self._differing[key] = None
        return self._differing[key]

    def outputs(self, goal: str, winner: str, loser: str, cells: list[str] | None) -> tuple[int, int]:
        """(K, N): the outputs of WINNER that reconstruct GOAL, of every
        round and of the cells of CELLS (None: every cell), N in all and K
        of them citing an inversion axiom that WINNER and LOSER state
        differently at the output's cell.  GOAL is attributed when K is not
        0."""
        unpaired = set()
        found = total = 0
        for r in self.run.rounds:
            for cell, prover, _ in self.run.successes.get((winner, r), {}).get(goal, ()):
                if cells is not None and cell not in cells:
                    continue
                total += 1
                cited = self.cited((winner, r, cell, prover, goal))
                if not cited:
                    continue
                differing = self.differing(winner, loser, cell, goal)
                if differing is None:
                    unpaired.add((winner, loser, cell, goal))
                elif cited & differing:
                    found += 1
        if not found:
            self.unpaired |= unpaired
        return found, total


@dataclass
class KindTerms:
    """The goals of the list counted for a kind, in the order of the list:
    the gained, kept and intermittent toward a gain among the goals paired
    in all and keep-K, those that follow it and the intermittent toward
    following among the goals paired in every arm of the reading; the
    outputs (K, N) of Attribution.outputs of each gained and kept goal; the
    size of the affected subset of keep-K against all in the scope; the
    goals paired in all and keep-K that differ by reconstruction alone; and
    the rounds the terms are read in (kind_terms)."""

    gained: list[str]
    kept: list[str]
    follows: list[str]
    toward_following: list[str]
    toward_gain: list[str]
    outputs: dict[str, tuple[int, int]]
    affected: int
    reconstruction_only: list[str]
    rounds: Patterns

    @property
    def gained_attributed(self) -> list[str]:
        return [goal for goal in self.gained if self.outputs[goal][0]]

    @property
    def kept_attributed(self) -> list[str]:
        return [goal for goal in self.kept if self.outputs[goal][0]]


def kind_terms(run: summary.PairedRun, found: Patterns, shared: Patterns, attribution: Attribution,
               kind: str, cells: list[str] | None) -> KindTerms:
    """The terms of KIND in the scope CELLS (None: every cell), FOUND the
    rounds of every arm in the scope (patterns) and SHARED those of sound
    and core compared as a pair (sound_and_core), read with the rounds of
    reading.  Outside the affected subset of keep-KIND against all in the
    scope every cell is tied or has no problem in either arm, so the two
    arms' rounds read are the same and the goal is neither gained, kept nor
    intermittent toward a gain.  A goal whose rounds in FOUND differ between
    all and keep-KIND, and whose rounds read do not, differs by
    reconstruction alone: it is listed in reconstruction_only.  Rounds
    that are the same in FOUND are the same read."""
    read = reading(run, found, shared, kind, cells)
    by_kind = paired_in(run, [ALL, keep(kind)])
    by_every = paired_in(run, reading_arms(run))
    pair = [goal for goal in run.goals if goal in by_kind]
    every_arm = [goal for goal in run.goals if goal in by_every]
    won = [goal for goal in pair if gained(read, kind, goal)]
    lost = [goal for goal in pair if kept(read, kind, goal)]
    return KindTerms(
        won, lost,
        [goal for goal in lost if goal in by_every and follows(run, read, kind, goal)],
        [goal for goal in every_arm if toward_following(run, read, kind, goal)],
        [goal for goal in pair if toward_gain(read, kind, goal)],
        {**{goal: attribution.outputs(goal, ALL, keep(kind), cells) for goal in won},
         **{goal: attribution.outputs(goal, keep(kind), ALL, cells) for goal in lost}},
        len(summary.affected(run, ALL, keep(kind), cells).goals),
        [goal for goal in pair if found[ALL][goal] != found[keep(kind)][goal]
         and read[ALL][goal] == read[keep(kind)][goal]],
        read,
    )


def left_out(run: summary.PairedRun) -> list[tuple[str, list[str], list[str]]]:
    """The goals of the list not paired in every arm of the reading, in its
    order (paired_in), each with the arms that have no problem of it in any
    cell and the kinds whose gains and side of keeping leave it out, those
    for which all and keep-K are not paired."""
    arms = reading_arms(run)
    paired = paired_in(run, arms)
    by_kind = {kind: paired_in(run, [ALL, keep(kind)]) for kind in KINDS}
    return [(goal, [arm for arm in arms if not run.problem_cells(arm, goal)],
             [kind for kind in KINDS if goal not in by_kind[kind]])
            for goal in run.goals if goal not in paired]


def differing_goals(run: summary.PairedRun, goals: list[str]) -> list[str]:
    """The goals of GOALS, in their order, whose set of reconstructed rounds
    differs between sound and core over every cell or at one premise count
    (paired_summary.compare).  A goal's rounds over every cell are those of
    its premise counts together, so a difference over every cell is one at
    some premise count, and the premise counts are compared alone."""
    differing = set().union(*(summary.compare(run, SOUND, CORE, goals, [cell]).differing for cell in run.cells))
    return [goal for goal in goals if goal in differing]


def write_differing(run: summary.PairedRun, listed: Path, out: Path) -> list[str]:
    """Write to OUT the first line of the goal list LISTED, its preparation
    command, and every goal of it whose reconstructed rounds differ between
    sound and core over every cell or at one premise count
    (differing_goals); return those goals.  Every goal of
    LISTED must be a goal of RUN.  A list holds at least one goal, so with
    none OUT is not written, and must not exist: a list left there by an
    earlier reading would be taken for this one's."""
    first = layout.read_text(listed).splitlines()[0]
    _, goals = layout.read_list(listed)
    absent = [goal for goal in goals if goal not in run.listed]
    if absent:
        raise LayoutError(f"{listed}: {len(absent)} goals are not goals of {run.out}, such as {absent[0]}")
    found = differing_goals(run, goals)
    if not found:
        if out.exists():
            raise LayoutError(f"no goal of {listed} differs between sound and core, and {out} exists: "
                              "remove it, no list replaces it")
        return found
    try:
        out.write_text(first + "\n" + "".join(f"{goal}\n" for goal in found))
    except OSError as error:
        raise LayoutError(f"{out}: {error.strerror}") from None
    return found
