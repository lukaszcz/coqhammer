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
reconstructs it.  eval/README.md ("Reading a run by kind of guard") defines
the terms."""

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


def gained(found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is gained by omitting KIND: reconstructed in every round under
    all and in no round under keep-KIND."""
    return every(found[ALL][goal]) and never(found[keep(kind)][goal])


def kept(found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is on the side of keeping KIND: reconstructed in every round
    under keep-KIND and in no round under all."""
    return every(found[keep(kind)][goal]) and never(found[ALL][goal])


def follows(run: summary.PairedRun, found: Patterns, kind: str, goal: str) -> bool:
    """GOAL is reconstructed in every round of every arm that holds the
    guards of KIND and in no round of any arm that lacks them."""
    return (all(every(found[arm][goal]) for arm in holding(kind))
            and all(never(found[arm][goal]) for arm in lacking(run, kind)))


def toward_following(run: summary.PairedRun, found: Patterns, kind: str, goal: str) -> bool:
    """GOAL does not follow KIND, and is reconstructed in a majority of the
    rounds of every arm that holds its guards and in a minority of the rounds
    of every arm that lacks them."""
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
    an output that reconstructs it in the winning arm, in a round and an
    allowed cell, cites an inversion axiom that the two arms' problems of
    that cell state differently (inversions.compare).  The cores are read
    by prover_core.read_core; an output whose core cannot be read cites
    nothing, and is kept in UNREADABLE with the reason.  When the other arm
    has no problem of the goal at the output's cell there is no pair of
    problems to compare and the output attributes nothing; such an output
    that cites an inversion axiom, of a goal that attributed finds not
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
        path = layout.problems_dir(self.run.out, arm, cell) / f"{goal}.p"
        try:
            return inversions.inversion_axioms(layout.read_text(path))
        except inversions.InversionError as error:
            raise LayoutError(f"{path}: {error}") from None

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

    def attributed(self, goal: str, winner: str, loser: str, cells: list[str] | None) -> bool:
        unpaired = set()
        for r in self.run.rounds:
            for cell, prover, _ in self.run.successes.get((winner, r), {}).get(goal, ()):
                if cells is not None and cell not in cells:
                    continue
                cited = self.cited((winner, r, cell, prover, goal))
                if not cited:
                    continue
                differing = self.differing(winner, loser, cell, goal)
                if differing is None:
                    unpaired.add((winner, loser, cell, goal))
                elif cited & differing:
                    return True
        self.unpaired |= unpaired
        return False


@dataclass
class KindTerms:
    """The goals of the list counted for a kind, in the order of the list."""

    gained: list[str]
    gained_attributed: list[str]
    kept: list[str]
    kept_attributed: list[str]
    follows: list[str]
    toward_following: list[str]
    toward_gain: list[str]


def kind_terms(run: summary.PairedRun, found: Patterns, attribution: Attribution, kind: str,
               cells: list[str] | None) -> KindTerms:
    goals = run.goals
    won = [goal for goal in goals if gained(found, kind, goal)]
    lost = [goal for goal in goals if kept(found, kind, goal)]
    return KindTerms(
        won, [goal for goal in won if attribution.attributed(goal, ALL, keep(kind), cells)],
        lost, [goal for goal in lost if attribution.attributed(goal, keep(kind), ALL, cells)],
        [goal for goal in lost if follows(run, found, kind, goal)],
        [goal for goal in goals if toward_following(run, found, kind, goal)],
        [goal for goal in goals if toward_gain(found, kind, goal)],
    )


def differing_goals(run: summary.PairedRun, goals: list[str]) -> list[str]:
    """The goals of GOALS, in their order, whose set of reconstructed rounds
    differs between sound and core, over every cell."""
    by_sound = summary.round_patterns(run, SOUND, goals)
    by_core = summary.round_patterns(run, CORE, goals)
    return [goal for goal in goals if by_sound[goal] != by_core[goal]]


def write_differing(run: summary.PairedRun, listed: Path, out: Path) -> list[str]:
    """Write to OUT the first line of the goal list LISTED, its preparation
    command, and every goal of it whose reconstructed rounds differ between
    sound and core (differing_goals); return those goals.  Every goal of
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
