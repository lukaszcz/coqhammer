#!/usr/bin/env python3
"""Read a complete result directory of the paired runner by kind of guard, as
Markdown on standard output: per kind, the size of its affected subset, the
goals gained by omitting its guards and those on the side of keeping them,
with their attribution, the goals that follow the kind and the intermittent
ones; the stable differences of null against sound; the rounds of every
goal counted in every arm; and the goals not paired, which are left out.
With --differing, write the goals of a list whose reconstructed rounds
differ between sound and core over all cells or at one premise count.
eval/README.md ("Reading a run by kind of guard") defines every term;
kinds_summary.py computes them."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import inversions  # noqa: E402
import kinds_summary as kinds  # noqa: E402
import paired_layout as layout  # noqa: E402
import paired_summary as summary  # noqa: E402
from paired_layout import LayoutError  # noqa: E402
from paired_summary import goal_list, table  # noqa: E402


class Report:
    """The reading of RUN by kind, over all cells and per premise count."""

    def __init__(self, run: summary.PairedRun, directory: str) -> None:
        self.run = run
        self.directory = directory
        self.arms = kinds.reading_arms(run)
        self.attribution = kinds.Attribution(run)
        self.parts: list[str] = []

    def text(self) -> str:
        self.header()
        for cells in kinds.scopes(self.run):
            self.scope("## Over all cells" if cells is None else f"## Premise count `{cells[0]}`", cells)
        self.unreadable()
        self.unpaired()
        return "\n\n".join(self.parts) + "\n"

    def header(self) -> None:
        run = self.run
        core = ("`core` is an arm that lacks the guards of every kind." if kinds.CORE in run.arms
                else "There is no `core` arm.")
        lines = summary.run_lines(
            run, self.directory,
            "A goal is reconstructed in an arm and a round when an output of an allowed cell "
            f"reconstructs it, as in the endpoint of `summarize-paired.py`. {core} "
            + summary.stable_rounds(run, "A stable difference below (gained by omitting a kind, or on the side "
                                         "of keeping it)"))
        rows = [[f"`{kind}`", " ".join(kinds.holding(kind)), " ".join(kinds.lacking(run, kind))]
                for kind in kinds.KINDS]
        self.parts += ["# Run by kind of guard", "## Run", lines, summary.time_caveat(run, self.arms),
                       table(["kind", "arms that hold its guards", "arms that lack them"], rows, align="lll")]
        self.left_out()

    def left_out(self) -> None:
        run = self.run
        found = kinds.patterns(run, None)
        rows = [[f"`{goal}`", " ".join(without), " ".join(f"`{kind}`" for kind in by_kind) or "none",
                 *(summary.pattern_text(found[arm][goal]) for arm in self.arms)]
                for goal, without, by_kind in kinds.left_out(run)]
        self.parts += [
            "### Goals not paired",
            "Goals of the list with a problem in some cell in some arm and in no cell in another. Each is left "
            "out of `follow it` and of the intermittent toward following of every kind, of `Null against "
            "sound` when one of those two arms has a problem of it and the other none, and of the gains, "
            "the side of keeping and the intermittent toward a gain of the kinds `K` named, those for which "
            "one of `all` and `keep-K` has a problem of it and the other none. Rounds over all cells.",
            table(["goal", "arms without a problem", "kinds left out", *self.arms], rows, align="lll")
            if rows else "None.",
        ]

    def scope(self, title: str, cells: list[str] | None) -> None:
        run = self.run
        found = kinds.patterns(run, cells)
        shared = kinds.sound_and_core(run, cells)
        terms = {kind: kinds.kind_terms(run, found, shared, self.attribution, kind, cells) for kind in kinds.KINDS}
        rows = [[f"`{kind}`", t.affected, len(t.gained), len(t.gained_attributed), len(t.kept),
                 len(t.kept_attributed), len(t.follows), len(t.toward_following), len(t.toward_gain)]
                for kind, t in terms.items()]
        noise, noise_rounds = kinds.null_against_sound(run, cells)
        self.parts += [
            title, "### By kind",
            table(["kind", "affected", "gained by omitting it", "attributed", "on the side of keeping it",
                   "attributed", "follow it", "intermittent toward following", "intermittent toward a gain"], rows),
            "`affected`: the goals paired in `all` and `keep-K` with at least one cell of the scope whose "
            "problem differs between the two arms, the population of the counts after it. `gained by omitting "
            "it`: reconstructed in every round under `all` and in none under `keep-K`; `on the side of keeping "
            "it`: the reverse, and `follow it` those of them reconstructed in every round of every arm that "
            "holds the guards and in none of any arm that lacks them. `attributed`: some output that "
            "reconstructs the goal in the winning arm, in some round and cell of the scope, cites an "
            "inversion axiom that `all` and `keep-K` state differently at its cell; `Goals` gives how many "
            "of those outputs do (`yes (K of N)`). The intermittent goals are counted apart from these. Two "
            "arms compared take a round's replay at a cell where their problems of the goal are "
            "byte-identical as common to both, a success when either reconstructs it there. A goal not "
            "paired is left out (see Run).",
            "### Reconstruction alone",
            "Goals paired in `all` and `keep-K` whose rounds differ between the two arms, and agree when the "
            "replays at the cells where their problems are byte-identical are common to both. The outputs "
            "of the provers at such a cell in one arm are copies of those in the other, but their replays "
            "are compiled in each arm: the rounds differ by reconstruction alone. They are counted neither "
            "as gained by omitting the kind, nor as on the side of keeping it, nor as intermittent toward a "
            "gain. Their rounds below are each arm's own.",
            self.reconstruction_only(found, terms),
            "### Null against sound",
            f"Reconstructed in every round under `null` and in none under `sound`: {len(noise.gains)} "
            f"({goal_list(noise.gains)}); the reverse: {len(noise.losses)} ({goal_list(noise.losses)}).",
            "### Goals",
            self.goals(found, terms, noise, noise_rounds),
        ]

    def reconstruction_only(self, found: kinds.Patterns, terms: dict[str, kinds.KindTerms]) -> str:
        """The table of the goals of KindTerms.reconstruction_only of every
        kind, with their rounds under all and keep-K."""
        rows = [[f"`{kind}`", f"`{goal}`", summary.pattern_text(found[kinds.ALL][goal]),
                 summary.pattern_text(found[kinds.keep(kind)][goal])]
                for kind, t in terms.items() for goal in t.reconstruction_only]
        return table(["kind", "goal", "all", "keep-K"], rows, align="llll") if rows else "None."

    def goals(self, found: kinds.Patterns, terms: dict[str, kinds.KindTerms],
              noise: summary.Comparison, noise_rounds: kinds.Patterns) -> str:
        """The table of every goal counted, with its rounds in every arm as
        its reading takes them: those of KindTerms.rounds for a kind, and
        for null against sound those of FOUND with NOISE_ROUNDS for the two
        arms."""
        rows = []
        for kind, t in terms.items():
            for goal in self.run.goals:
                readings = [label for label, goals in (
                    ("gained", t.gained), ("kept", t.kept), ("follows", t.follows),
                    ("toward following", t.toward_following), ("toward a gain", t.toward_gain)) if goal in goals]
                if not readings:
                    continue
                attributed = "—"
                if goal in t.outputs:
                    cites, outputs = t.outputs[goal]
                    attributed = f"{'yes' if cites else 'no'} ({cites} of {outputs})"
                rows.append([f"`{kind}`", f"`{goal}`", ", ".join(readings), attributed,
                             *(summary.pattern_text(t.rounds[arm][goal]) for arm in self.arms)])
        read = {**found, **noise_rounds}
        for label, goals in (("null only", noise.gains), ("sound only", noise.losses)):
            rows += [["—", f"`{goal}`", label, "—", *(summary.pattern_text(read[arm][goal]) for arm in self.arms)]
                     for goal in goals]
        if not rows:
            return "No goal is counted."
        return table(["kind", "goal", "reading", "attributed", *self.arms], rows, align="llll")

    def unreadable(self) -> None:
        cores = self.attribution.unreadable
        if not cores:
            return
        rows = [[" ".join(map(str, key)), reason] for key, reason in sorted(cores.items())]
        self.parts += ["## Unreadable cores",
                       "These outputs reconstruct a goal counted above; their cores could not be read, so "
                       "they cite nothing in the attribution.",
                       table(["arm round cell prover goal", "reason"], rows, align="ll")]

    def unpaired(self) -> None:
        outputs = self.attribution.unpaired
        if not outputs:
            return
        rows = [[f"`{goal}`", winner, loser, cell] for winner, loser, cell, goal in sorted(
            outputs, key=lambda output: (output[3], output[0], output[1], output[2]))]
        self.parts += ["## Outputs without a pair of problems",
                       "These outputs reconstruct a goal counted above in the winning arm and cite an inversion "
                       "axiom, but the other arm has no problem of the goal at their cell: there is no pair of "
                       "problems to compare, and they attribute nothing. Each is listed when the goal is not "
                       "attributed over all cells, or at the output's premise count.",
                       table(["goal", "winning arm", "other arm", "cell"], rows, align="llll")]


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="summarize-kinds.py",
        description="Read a complete result directory of run-paired-eval.sh by kind of guard.",
    )
    parser.add_argument("dir", metavar="DIR", help="the result directory")
    parser.add_argument("--differing", action="store_true",
                        help="write the goals of --list whose reconstructed rounds differ between sound and core, "
                             "over all cells or at one premise count")
    parser.add_argument("--list", metavar="LIST", type=Path, help="with --differing: the goal list")
    parser.add_argument("--out", metavar="FILE", type=Path, help="with --differing: the list file to write")
    args = parser.parse_args(argv)
    if args.differing != (args.list is not None) or args.differing != (args.out is not None):
        parser.error("--differing, --list and --out go together")
    return args


def main(argv: list[str]) -> int:
    args = parse_args(argv)
    out = Path(args.dir)
    try:
        with layout.reading(out):
            run = summary.read_run(out)
            if args.differing:
                kinds.require_arms(run, (kinds.SOUND, kinds.CORE))
                found = kinds.write_differing(run, args.list, args.out)
                text = (f"{len(found)} goals of {args.list} differ between sound and core: written to {args.out}\n"
                        if found else
                        f"no goal of {args.list} differs between sound and core: {args.out} is not written\n")
            else:
                kinds.require_arms(run, kinds.KIND_ARMS)
                text = Report(run, args.dir).text()
    except (LayoutError, OSError, inversions.InversionError) as error:
        print(f"summarize-kinds.py: {layout.describe(error)}", file=sys.stderr)
        return 2
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
