#!/usr/bin/env python3
"""Tests of summarize-paired.py and paired_summary.py on hand-made result
trees of the paired runner, written through paired_layout.py's own writers,
schemas and digests, so that a tree is complete exactly when the runner's
definition says so."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import fcntl
import hashlib
import json
import shutil
import subprocess
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parents[1] / "tools"
SCRIPT = TOOLS / "summarize-paired.py"
sys.path.insert(0, str(TOOLS))

import paired_layout as layout  # noqa: E402
import paired_summary as summary  # noqa: E402
from paired_layout import Arm  # noqa: E402

CELLS = ("knn-32", "knn-128")
PROVERS = ("eprover", "vampire")
LIMIT = 10
SOURCE = "hand.v"


# The packages of the opam switch that the runner of a hand-made tree read.
PACKAGES = {"rocq-core": "9.2.0", "rocq-stdpp": "1.13.0", "coq-core": "9.2.0", "ocaml": "5.3.0"}


class Tree:
    """A complete result directory made by hand: problems per arm, cell and
    goal; for every problem, round and prover a run, by default GaveUp in
    1 s, or the status, CPU time and replay result given; ties to another
    arm's run; and a compilation of one source file per arm and round.  One
    invocation of the runner on a list of eval/frozen wrote every row,
    unless INVOCATIONS has more and ROW_INVOCATION or REPLAY_INVOCATION
    names another for a row; the reasons of generation.tsv for the goals
    without a problem are those of an external arm, absent, unless REASONS
    gives another."""

    def __init__(self, root: Path, goals: list[str], arms: list[Arm], rounds: int = 3,
                 provers: tuple[str, ...] = PROVERS, cells: tuple[str, ...] = CELLS,
                 atp_time: int = LIMIT) -> None:
        self.root = root
        self.goals = goals
        self.arms = arms
        self.rounds = rounds
        self.provers = provers
        self.cells = cells
        self.atp_time = atp_time
        self.problems: dict[tuple, str] = {}
        self.runs: dict[tuple, dict] = {}
        self.replay_cpu: dict[tuple, float] = {}
        self.generation_cpu = {arm.name: 5.0 for arm in arms}
        self.invocations = [{"commit": "0123456789abcdef", "jobs": 4, "worktree_modified": False}]
        # By RUN_KEY, and by (arm, round).
        self.row_invocation: dict[tuple, int] = {}
        self.replay_invocation: dict[tuple, int] = {}
        # (arm, cell, goal) -> (reason, notice).
        self.reasons: dict[tuple, tuple[str, str]] = {}
        self.list_path = "/repo/eval/frozen/hand-made.txt"
        self.tracked = True
        self.packages: dict | None = dict(PACKAGES)

    def problem(self, goal: str, arms: list[str] | None = None, cells=CELLS, text: str | None = None) -> None:
        for arm in arms or [arm.name for arm in self.arms]:
            for cell in cells:
                self.problems[(arm, cell, goal)] = text or f"fof(a, axiom, p_{goal}).\nfof(c, conjecture, q({cell})).\n"

    def run(self, arm: str, rounds, cell: str, prover: str, goal: str, status: str = "Theorem",
            cpu: float = 1.0, result: str | None = None, tied_to: str | None = None,
            core: str = "") -> None:
        """RESULT: a winning tactic, "Failure", "no_result" (replayed, the
        plugin raised), or None for Failure on a replayed status.  CORE: the
        lines of the output after its status line and a comment naming the
        run."""
        for r in rounds:
            self.runs[(arm, r, cell, prover, goal)] = {
                "status": status, "cpu": cpu, "result": result, "tied_to": tied_to, "core": core}

    def win(self, arm: str, goal: str, rounds, cell: str = "knn-32", prover: str = "eprover",
            tactic: str = "hauto", core: str = "") -> None:
        self.run(arm, rounds, cell, prover, goal, result=tactic, core=core)

    def arm(self, name: str) -> Arm:
        return next(arm for arm in self.arms if arm.name == name)

    def build(self) -> Path:
        root = self.root
        root.mkdir(parents=True)
        (root / layout.LOCK).touch()
        (root / layout.LIST_COPY).write_text(
            "# ./prepare-corpus.sh hand-made\n" + "".join(f"{goal}\n" for goal in self.goals))
        hooked = sorted(set(self.goals) | {goal for _, _, goal in self.problems})
        for arm in self.arms:
            for cell in self.cells:
                layout.problems_dir(root, arm.name, cell).mkdir(parents=True)
            rows = []
            for cell in self.cells:
                for goal in sorted(g for a, c, g in self.problems if a == arm.name and c == cell):
                    path = layout.problems_dir(root, arm.name, cell) / f"{goal}.p"
                    path.write_text(self.problems[(arm.name, cell, goal)])
                    if not (arm.legacy or arm.external):
                        path.with_suffix(".prov").write_text(f"# sha256 {layout.sha256_file(path)}\n")
                    rows.append(layout.problem_row(cell, path))
            layout.write_tsv(layout.problems_tsv(root, arm.name), layout.PROBLEMS_COLUMNS, rows)
            reasons = layout.generation_rows(self.goals, list(self.cells),
                                             {(row["cell"], row["goal"]) for row in rows}, None)
            for row in reasons:
                if (arm.name, row["cell"], row["goal"]) in self.reasons:
                    row["reason"], row["notice"] = self.reasons[(arm.name, row["cell"], row["goal"])]
            layout.write_tsv(layout.generation_tsv(root, arm.name), layout.GENERATION_COLUMNS, reasons)
            if arm.external:
                (layout.arm_dir(root, arm.name) / layout.BASED_ON).write_text(arm.based_on + "\n")
            else:
                sources = layout.work_dir(root, arm.name) / "problems"
                sources.mkdir(parents=True)
                (sources / SOURCE).write_text("".join(
                    f'Lemma {goal} : True.\nProof.\n  hammer_hook "hand" "{goal}".\nAdmitted.\n' for goal in hooked))
                layout.write_tsv(layout.sources_tsv(root, arm.name), layout.SOURCES_COLUMNS,
                                 layout.source_rows(layout.work_dir(root, arm.name)))
        manifest = {
            "settings": {
                "atp_time": self.atp_time, "cells": list(self.cells), "provers": list(self.provers),
                "mode": "plain",
                "list_sha256": layout.sha256_file(root / layout.LIST_COPY), "cells_env_sha256": "0" * 64,
                "binaries": {}, "harness_sha256": layout.harness_digest({}), "jobs": 4,
                "libraries_sha256": layout.libraries_digest(self.packages),
            },
            "rounds": self.rounds,
            "list": {"path": self.list_path, "tracked_unmodified": self.tracked, "goals": len(self.goals)},
            "arms": [{"definition": arm.definition(), "generation": {
                "commit": "0123456789abcdef", "worktree_modified": False,
                "wall_seconds": None, "cpu_seconds": None, "source_digest": "1" * 64,
            } if arm.external else {
                "commit": "0123456789abcdef", "worktree_modified": False,
                "wall_seconds": 2.0, "cpu_seconds": self.generation_cpu[arm.name],
                "plugin": {"digest": f"{arm.name}-digest-0123456789", "rocq_version": "The Rocq Prover"},
            }} for arm in self.arms],
            "invocations": [dict(entry, argv=[], started="2026-01-01T00:00:00+00:00", rounds=self.rounds)
                            for entry in self.invocations],
            "harness": {},
            "packages": self.packages,
        }
        layout.write_manifest(root, manifest)
        rows = self._runs()
        layout.write_tsv(root / layout.RUNS, layout.RUNS_COLUMNS, rows)
        self._replays(manifest)
        return root

    def _runs(self) -> list[dict]:
        root = self.root
        rows: dict[tuple, dict] = {}
        pending = []
        for arm in self.arms:
            statuses = layout.replayed_statuses(self.arm(layout.replay_source(arm)))
            for (name, cell, goal), text in sorted(self.problems.items()):
                if name != arm.name:
                    continue
                prov = next(row["prov_sha256"] for row in layout.read_problems(root, arm.name)
                            if (row["cell"], row["goal"]) == (cell, goal))
                for r in range(1, self.rounds + 1):
                    for prover in self.provers:
                        key = (arm.name, r, cell, prover, goal)
                        spec = self.runs.get(key, {"status": "GaveUp", "cpu": 1.0, "result": None, "tied_to": None,
                                                   "core": ""})
                        pending.append((key, spec, prov, statuses))
        # Runs first, then the cells tied to them.
        pending.sort(key=lambda item: item[1]["tied_to"] is not None)
        for key, spec, prov, statuses in pending:
            arm, r, cell, prover, goal = key
            stored = layout.output_path(root, arm, r, prover, cell, goal)
            stored.parent.mkdir(parents=True, exist_ok=True)
            if spec["tied_to"]:
                source = rows[(spec["tied_to"], *key[1:])]
                stored.write_bytes(layout.stored_output(root, source).read_bytes())
                rows[key] = dict(source, arm=arm, prov_sha256=prov, kind="tied", source_arm=spec["tied_to"],
                                 invocation=self.row_invocation.get(key, 0))
            else:
                line = "" if spec["status"] == layout.NO_STATUS else f"% SZS status {spec['status']}\n"
                stored.write_text(f"{line}% the run of {' '.join(map(str, key))}\n{spec['core']}")
                rows[key] = {
                    "arm": arm, "round": r, "cell": cell, "prover": prover, "goal": goal,
                    "problem_sha256": hashlib.sha256(self.problems[(arm, cell, goal)].encode()).hexdigest(),
                    "prov_sha256": prov, "output_sha256": layout.sha256_file(stored),
                    "status": spec["status"], "cpu_seconds": f"{spec['cpu']:.3f}", "kind": "run",
                    "source_arm": arm, "invocation": self.row_invocation.get(key, 0),
                }
            if rows[key]["status"] in statuses and spec["result"] != "no_result":
                result = layout.result_path(root, arm, r, prover, cell, goal)
                result.parent.mkdir(parents=True, exist_ok=True)
                tactic = spec["result"]
                result.write_text(f"Failure {goal} {prover}-{cell}\n" if tactic in (None, "Failure")
                                  else f"Success {goal} {prover}-{cell} {tactic}\n")
        return [rows[key] for key, _, _, _ in pending]

    def _replays(self, manifest: dict) -> None:
        root = self.root
        last = layout.last_runs(root)
        lines = layout.run_lines(root)
        rows = []
        for replay in layout.expected_replays(root, manifest):
            text = ""
            for key in replay.inputs:
                if last[key]["status"] in replay.statuses:
                    text += f"Reconstructing theorem {key[4]} ({key[3]}-{key[2]})...\n"
                    if self.runs.get(key, {}).get("result") == "no_result":
                        text += "Hammer error: the replay raised.\n"
            count = layout.count_replays(root, replay, last, text)
            assert count.finished, count
            rows.append({
                "arm": replay.arm, "round": replay.round, "file": replay.file,
                "inputs_sha256": layout.replay_inputs_digest(replay, last, lines),
                "outputs_sha256": layout.replay_outputs_digest(root, replay), "status": layout.COMPILED,
                "cpu_seconds": f"{self.replay_cpu.get((replay.arm, replay.round), 2.0):.3f}",
                "wall_seconds": "1.000", "replays": count.replays, "no_result": count.no_result,
                "unreplayed_contradictory": count.unreplayed_contradictory,
                "invocation": self.replay_invocation.get((replay.arm, replay.round), 0),
            })
        layout.write_tsv(root / layout.REPLAYS, layout.REPLAYS_COLUMNS, rows)


ALL = (1, 2, 3)
GOALS = ["g_gain", "g_loss", "g_inter", "g_tie", "g_most", "g_dep", "g_none", "g_lone", "g_cells"]


def main_tree(root: Path) -> Tree:
    """Two arms, ctl and cand, three rounds:
    g_gain   cand 111, ctl 000 (a stable gain); its knn-128 problem differs
    g_loss   ctl 111, cand 000 (a stable loss); cand's round-1 Theorem has no result
    g_inter  ctl 010, cand 111 (intermittent)
    g_tie    both 111; cand's cells are tied to ctl's runs, of 3 s; one win per
             round has a dep: on tactic, the other not
    g_most   cand 110, ctl 000 (a majority is not stable)
    g_dep    both 111, every win by a dep: on tactic or an sdepinvert step
    g_none   no problem in either arm
    g_lone   a problem in cand only (unpaired), reconstructed 111
    g_cells  a problem in both cells in cand, in knn-32 only in ctl; never reconstructed
    x_extra  not in the list; a problem and a Success in ctl
    ctl round 1: one Timeout of 12.5 s (capped) and a CPU time of 7 s for the
    compilation; ctl round 2: a Failure result for g_most; ctl round 3: a CPU
    time of 4.5 s for the compilation.
    A second invocation, in a modified worktree, ran cand's knn-128 cells of
    g_gain and g_loss in round 3, wrote cand's tied g_tie rows of round 3 and
    compiled cand's replays of round 3.  Generation reasons: ctl's g_lone a
    translation error at knn-32, which stops it before knn-128, and g_cells
    one at knn-128; cand's g_none not a proposition."""
    tree = Tree(root, GOALS, [Arm("ctl"), Arm("cand")])
    for goal in ("g_gain", "g_loss", "g_inter", "g_tie", "g_most", "g_dep"):
        tree.problem(goal)
    tree.problem("g_gain", ["cand"], ["knn-128"], text="fof(a, axiom, other).\n")
    tree.problem("g_lone", ["cand"])
    tree.problem("g_cells", ["ctl"], ["knn-32"])
    tree.problem("g_cells", ["cand"])
    tree.problem("x_extra", ["ctl"])
    tree.win("cand", "g_gain", ALL)
    tree.win("ctl", "g_loss", ALL, cell="knn-128", prover="vampire")
    tree.run("cand", (1,), "knn-32", "eprover", "g_loss", result="no_result")
    tree.win("ctl", "g_inter", (2,))
    tree.win("cand", "g_inter", ALL, prover="vampire")
    for prover in PROVERS:
        tree.run("ctl", ALL, "knn-32", prover, "g_tie", cpu=3.0,
                 result="hauto lq: on dep: on" if prover == "eprover" else "srun (eauto)")
        tree.run("cand", ALL, "knn-32", prover, "g_tie", tied_to="ctl",
                 result="hauto lq: on dep: on" if prover == "eprover" else "srun (eauto)")
    tree.win("cand", "g_most", (1, 2))
    for arm in ("ctl", "cand"):
        tree.win(arm, "g_dep", ALL, tactic="sauto dep: on")
        tree.win(arm, "g_dep", ALL, cell="knn-128", tactic="sinvert h; sdepinvert x; hauto lq: on")
    tree.win("cand", "g_lone", ALL)
    tree.win("ctl", "x_extra", ALL)
    tree.run("ctl", (1,), "knn-128", "eprover", "g_most", status="Timeout", cpu=12.5)
    tree.run("ctl", (1,), "knn-128", "vampire", "g_most", status=layout.NO_STATUS, cpu=4.0)
    tree.run("ctl", (2,), "knn-32", "eprover", "g_most", result="Failure")
    tree.replay_cpu[("ctl", 1)] = 7.0
    tree.replay_cpu[("ctl", 3)] = 4.5
    tree.invocations.append({"commit": "fedcba9876543210", "jobs": 4, "worktree_modified": True})
    for prover in PROVERS:
        for goal in ("g_gain", "g_loss"):
            tree.row_invocation[("cand", 3, "knn-128", prover, goal)] = 1
        tree.row_invocation[("cand", 3, "knn-32", prover, "g_tie")] = 1
    tree.replay_invocation[("cand", 3)] = 1
    stopped = "Hammer failed: stub | failure"
    tree.reasons[("ctl", "knn-32", "g_lone")] = (layout.TRANSLATION_ERROR, stopped)
    tree.reasons[("ctl", "knn-128", "g_lone")] = (layout.NOT_ATTEMPTED, stopped)
    tree.reasons[("ctl", "knn-128", "g_cells")] = (layout.TRANSLATION_ERROR, "CoqHammer bug: please report: stub")
    for cell in CELLS:
        tree.reasons[("cand", cell, "g_none")] = (layout.NOT_A_PROPOSITION, layout.NONE)
    return tree


def summarize(directory: Path, *options: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(SCRIPT), str(directory), *options],
                          capture_output=True, text=True)


def section(text: str, title: str) -> str:
    """The lines of TEXT from the heading TITLE to the next heading."""
    lines = text.splitlines()
    start = lines.index(title)
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith("#")), len(lines))
    return "\n".join(lines[start:end])


def tree_state(root: Path) -> list[tuple]:
    return sorted((str(path.relative_to(root)), path.is_file() and path.read_bytes(), path.stat().st_mtime_ns)
                  for path in root.rglob("*"))


class SummaryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = tempfile.TemporaryDirectory(prefix="summarize-paired-")
        cls.base = Path(cls.tmp.name)
        cls.main = main_tree(cls.base / "main").build()
        cls.paired = summary.read_run(cls.main)
        cls.output = summarize(cls.main, "--control", "ctl", "--candidate", "cand")
        assert cls.output.returncode == 0, cls.output.stderr

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def copy(self, name: str) -> Path:
        """A copy of the main tree."""
        root = self.base / name
        shutil.copytree(self.main, root)
        return root

    def assert_refused(self, result: subprocess.CompletedProcess, *messages: str) -> None:
        """RESULT is a refusal: status 2, nothing on standard output, and one
        line on standard error that holds MESSAGES."""
        self.assertEqual((result.returncode, result.stdout), (2, ""), result.stderr)
        self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)
        for message in messages:
            self.assertIn(message, result.stderr)

    def reconstructed(self, arm: str) -> list[list[str]]:
        return [sorted(summary.reconstructed(self.paired, arm, r)) for r in self.paired.rounds]

    def test_endpoint_per_round_over_every_goal_of_the_list(self):
        self.assertEqual(self.reconstructed("ctl"), [
            ["g_dep", "g_loss", "g_tie"], ["g_dep", "g_inter", "g_loss", "g_tie"], ["g_dep", "g_loss", "g_tie"]])
        self.assertEqual(self.reconstructed("cand"), [
            ["g_dep", "g_gain", "g_inter", "g_lone", "g_most", "g_tie"],
            ["g_dep", "g_gain", "g_inter", "g_lone", "g_most", "g_tie"],
            ["g_dep", "g_gain", "g_inter", "g_lone", "g_tie"]])
        endpoint = section(self.output.stdout, "## Endpoint")
        # Nine goals: g_none, without a problem, and the unpaired g_lone count.
        self.assertIn("| ctl | 3/9 (33.3%) | 4/9 (44.4%) | 3/9 (33.3%) |", endpoint)
        self.assertIn("| cand | 6/9 (66.7%) | 6/9 (66.7%) | 5/9 (55.6%) |", endpoint)

    def test_a_failure_result_is_not_reconstructed_and_stays_in_the_denominator(self):
        key = ("ctl", 2, "knn-32", "eprover", "g_most")
        self.assertEqual((self.paired.results[key].status, self.paired.results[key].outcome),
                         ("Theorem", summary.FAILURE))
        self.assertNotIn("g_most", summary.reconstructed(self.paired, "ctl", 2))
        self.assertEqual(summary.attempts(self.paired, "ctl", 2), summary.Attempts(6, 1, 0, 0))
        self.assertIn("| ctl | 3/9 (33.3%) | 4/9 (44.4%) | 3/9 (33.3%) |", section(self.output.stdout, "## Endpoint"))

    def test_endpoint_by_prover_is_a_diagnostic(self):
        # ctl: g_loss is reconstructed by Vampire only, g_dep and g_inter by
        # E only, g_tie by both.
        self.assertEqual(sorted(summary.reconstructed(self.paired, "ctl", 2, provers=["vampire"])), ["g_loss", "g_tie"])
        self.assertEqual(sorted(summary.reconstructed(self.paired, "ctl", 2, provers=["eprover"])),
                         ["g_dep", "g_inter", "g_tie"])
        self.assertEqual(summary.compare(self.paired, "ctl", "cand", ["g_loss"], provers=["eprover"]).losses, [])
        by_prover = section(self.output.stdout, "### By prover (diagnostic)")
        self.assertIn("A diagnostic, not the endpoint", by_prover)
        self.assertIn("| ctl | `eprover` | 2/9 (22.2%) | 3/9 (33.3%) | 2/9 (22.2%) |", by_prover)
        self.assertIn("| ctl | `vampire` | 2/9 (22.2%) | 2/9 (22.2%) | 2/9 (22.2%) |", by_prover)
        # The provers of the run are the light provers: no row of their own.
        self.assertIsNone(summary.light_provers(self.paired))
        self.assertNotIn("light", by_prover)

    def test_the_light_provers_when_the_run_has_more(self):
        root = self.base / "three-provers"
        tree = Tree(root, ["a", "b"], [Arm("ctl"), Arm("cand")], provers=("eprover", "vampire", "z3"))
        tree.problem("a")
        tree.problem("b")
        tree.win("cand", "a", ALL, prover="z3")
        tree.win("cand", "b", ALL, prover="vampire")
        tree.build()
        self.assertEqual(summary.light_provers(summary.read_run(root)), ["eprover", "vampire"])
        text = summarize(root).stdout
        self.assertIn("| cand | 2/2 (100.0%) | 2/2 (100.0%) | 2/2 (100.0%) |", section(text, "## Endpoint"))
        by_prover = section(text, "### By prover (diagnostic)")
        self.assertIn("and of the light provers only (`PROVERS_LIGHT` of `eval/frozen/cells.env`)", by_prover)
        self.assertIn("| cand | `z3` | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", by_prover)
        self.assertIn("| cand | light: `eprover` `vampire` | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", by_prover)

    def test_endpoint_per_premise_count(self):
        self.assertEqual(sorted(summary.reconstructed(self.paired, "ctl", 1, ["knn-128"])), ["g_dep", "g_loss"])
        by_cell = section(self.output.stdout, "### By premise count")
        self.assertIn("| ctl | `knn-32` | 2/9 (22.2%) | 3/9 (33.3%) | 2/9 (22.2%) |", by_cell)
        self.assertIn("| cand | `knn-128` | 1/9 (11.1%) | 1/9 (11.1%) | 1/9 (11.1%) |", by_cell)

    def test_stable_gains_losses_and_intermittent_differences(self):
        comparison = summary.compare(self.paired, "ctl", "cand", summary.paired_goals(self.paired, "ctl", "cand"))
        self.assertEqual(comparison.gains, ["g_gain"])
        self.assertEqual(comparison.losses, ["g_loss"])
        self.assertEqual(comparison.intermittent, [("g_inter", "010", "111"), ("g_most", "000", "110")])
        pair = section(self.output.stdout, "## Pair: candidate `cand` against control `ctl`")
        self.assertIn("| all | 1 | 1 | 2 |", pair)
        # knn-32: g_gain gained, g_inter and g_most intermittent; knn-128:
        # g_loss lost.
        self.assertIn("| `knn-32` | 1 | 0 | 2 |", pair)
        self.assertIn("| `knn-128` | 0 | 1 | 0 |", pair)
        self.assertIn("Stable gains: `g_gain`.", pair)
        self.assertIn("Stable losses: `g_loss`.", pair)
        self.assertNotIn("indicative", pair)
        self.assertIn("| `g_inter` | 010 | 111 |", self.output.stdout)

    def test_a_stable_difference_needs_every_round_whatever_their_number(self):
        root = self.base / "two-rounds"
        tree = Tree(root, ["a", "b"], [Arm("ctl"), Arm("cand")], rounds=2)
        tree.problem("a")
        tree.problem("b")
        tree.win("cand", "a", (1, 2))
        tree.win("cand", "b", (2,))
        tree.build()
        run = summary.read_run(root)
        comparison = summary.compare(run, "ctl", "cand", run.goals)
        self.assertEqual((comparison.gains, comparison.intermittent), (["a"], [("b", "00", "01")]))
        text = summarize(root, "--control", "ctl", "--candidate", "cand").stdout
        block = ("the decision rule takes 3 paired rounds (3/3 against 0/3) and reruns its intermittent "
                 "differences in one additional block of 3 rounds, run in a new output directory with the two "
                 "arms (the runner refuses to raise `--rounds` for some of a directory's arms) and read on its "
                 "own, ")
        self.assertIn("in all 2 rounds of one arm and in none of the other; " + block
                      + "so with 2 rounds these are not its stable differences.", text)
        self.assertIn("in all 3 rounds of one arm and in none of the other; " + block
                      + "so these are its stable differences.", self.output.stdout)

    def test_the_run_names_the_invocations_that_wrote_its_rows(self):
        self.assertEqual(summary.row_invocations(self.paired), [0, 1])
        self.assertEqual(summary.arm_invocations(self.paired, "ctl"), ([0], [0]))
        self.assertEqual(summary.arm_invocations(self.paired, "cand"), ([0, 1], [0, 1]))
        # 13 cells both arms have x 2 provers x 3 rounds; cand's knn-128
        # runs of g_gain and g_loss in round 3 are apart, its tied g_tie
        # rows of round 3 count by ctl's runs.
        self.assertEqual(summary.unpaired_in_time(self.paired, "ctl", "cand"), (4, 78))
        run = section(self.output.stdout, "## Run")
        self.assertIn("| cand | workspace plugin |  | `cand-digest-` | `0123456789ab` | 0, 1 | 0, 1 |", run)
        self.assertIn("| ctl | workspace plugin |  | `ctl-digest-0` | `0123456789ab` | 0 | 0 |", run)
        invocations = section(self.output.stdout, "### Invocations")
        self.assertIn("2 of the 2 invocations of the runner on the directory wrote the rows read here", invocations)
        self.assertIn("| 0 | `0123456789ab` | 4 | unmodified |", invocations)
        self.assertIn("| 1 | `fedcba987654` | 4 | **modified** |", invocations)
        self.assertIn("4 of the 78 cells of goals of the list that both `ctl` and `cand` have, by round, cell, "
                      "prover and goal, were run by two invocations, a tied cell counting by the run it copied. "
                      "Such cells are not paired in time: this matters for the cost and for the results near "
                      "the time limit, not for the ties, which are exact by bytes.", invocations)
        self.assertNotIn("cells of goals of the list that both", section(summarize(self.main).stdout,
                                                                          "### Invocations"))
        root = self.base / "one-invocation"
        tree = Tree(root, ["a"], [Arm("ctl"), Arm("cand")])
        tree.problem("a")
        tree.invocations.append({"commit": "fedcba9876543210", "jobs": 4, "worktree_modified": False})
        tree.replay_invocation[("cand", 1)] = 1
        tree.build()
        invocations = section(summarize(root, "--control", "ctl", "--candidate", "cand").stdout,
                              "### Invocations")
        self.assertIn("2 of the 2 invocations", invocations)
        self.assertIn("Every cell of the pair `ctl` and `cand` was run in one invocation.", invocations)

    def test_the_run_is_compared_with_the_frozen_configuration(self):
        run = section(self.output.stdout, "## Run")
        self.assertIn("the file `hand-made.txt` of `eval/frozen`, tracked and unmodified when the run began.", run)
        self.assertEqual(summary.frozen_differences(self.paired), [
            ("CELLS", "knn-32 knn-128", "knn-32 knn-128 knn-1024"),
            ("PROVERS", "eprover vampire", "eprover vampire z3 cvc4")])
        self.assertIn("- **Not the frozen configuration** of `eval/frozen/cells.env`: `CELLS` is `knn-32 knn-128` "
                      "here, `knn-32 knn-128 knn-1024` there; `PROVERS` is `eprover vampire` here, `eprover "
                      "vampire z3 cvc4` there.", run)
        frozen = layout.load_cells_env(layout.CELLS_ENV)
        root = self.base / "frozen"
        tree = Tree(root, ["a"], [Arm("ctl"), Arm("cand")], rounds=int(frozen["ROUNDS"]),
                    provers=tuple(frozen["PROVERS"].split()), cells=tuple(frozen["CELLS"].split()),
                    atp_time=int(frozen["ATP_TIME"]))
        tree.problem("a", cells=tree.cells)
        tree.list_path = "/elsewhere/eval/frozen/tuning.txt"
        tree.tracked = False
        tree.build()
        self.assertEqual(summary.frozen_differences(summary.read_run(root)), [])
        run = section(summarize(root).stdout, "## Run")
        self.assertIn("- Frozen configuration: the cells, provers, ATP limit and rounds are those of "
                      "`eval/frozen/cells.env`.", run)
        self.assertIn("**not a frozen list**: `tuning.txt` of `eval/frozen` was untracked or modified when the "
                      "run began.", run)
        root = self.base / "two-rounds-elsewhere"
        tree = Tree(root, ["a"], [Arm("ctl")], rounds=2, atp_time=5)
        tree.problem("a")
        tree.list_path = "/repo/eval/lists/mine.txt"
        tree.build()
        run = section(summarize(root).stdout, "## Run")
        self.assertIn("**not a frozen list**: `mine.txt` is not a file of `eval/frozen`.", run)
        self.assertIn("`ATP_TIME` is `5` here, `10` there; `ROUNDS` is `2` here, `3` there.", run)

    def test_the_run_gives_the_versions_of_the_installed_libraries(self):
        self.assertIn("- Libraries, the `rocq-*` and `coq-*` packages of the opam switch of the runner's `rocq`, "
                      "to which the directory is bound: `coq-core` 9.2.0, `rocq-core` 9.2.0, `rocq-stdpp` 1.13.0.",
                      section(self.output.stdout, "## Run"))
        root = self.base / "no-packages"
        tree = Tree(root, ["a"], [Arm("ctl")])
        tree.problem("a")
        tree.packages = None
        tree.build()
        self.assertIn("- Libraries: not recorded, since the runner found no readable `.opam-switch/switch-state` "
                      "in the opam switch of its `rocq`.", section(summarize(root).stdout, "## Run"))

    def test_the_generation_reasons_are_counted_and_the_errors_listed(self):
        self.assertEqual(summary.reason_counts(self.paired, "ctl")["knn-128"],
                         Counter({"problem": 6, "error": 1, "not-attempted": 1, "absent": 1}))
        self.assertEqual(summary.translation_errors(self.paired, "ctl"), [
            ("g_lone", "knn-32", "Hammer failed: stub | failure"),
            ("g_cells", "knn-128", "CoqHammer bug: please report: stub")])
        self.assertEqual(summary.translation_errors(self.paired, "cand"), [])
        self.assertEqual(summary.missing_reasons(self.paired, "ctl", "g_lone"), [
            ("error", "Hammer failed: stub | failure", ["knn-32"]),
            ("not-attempted", "Hammer failed: stub | failure", ["knn-128"])])
        self.assertEqual(summary.missing_reasons(self.paired, "cand", "g_none"),
                         [("not-a-proposition", "-", ["knn-32", "knn-128"])])
        reasons = section(self.output.stdout, "### Generation reasons")
        self.assertIn("| arm | cell | `problem` | `not-a-proposition` | `error` | `not-attempted` | `absent` |",
                      reasons)
        self.assertIn("| ctl | `knn-32` | 7 | 0 | 1 | 0 | 1 |", reasons)
        self.assertIn("| ctl | `knn-128` | 6 | 0 | 1 | 1 | 1 |", reasons)
        self.assertIn("| cand | `knn-128` | 8 | 1 | 0 | 0 | 0 |", reasons)
        self.assertIn("| ctl | `g_lone` | `knn-32` | Hammer failed: stub \\| failure |", reasons)
        self.assertIn("| ctl | `g_cells` | `knn-128` | CoqHammer bug: please report: stub |", reasons)
        # The reasons change no score: g_none and g_lone stay in the
        # denominator of both arms.
        self.assertIn("| ctl | 3/9 (33.3%) |", section(self.output.stdout, "## Endpoint"))

    def test_unpaired_goals_are_listed_and_in_no_comparison(self):
        self.assertEqual(summary.unpaired(self.paired, "ctl", "cand"), ["g_lone"])
        self.assertNotIn("g_lone", summary.paired_goals(self.paired, "ctl", "cand"))
        unpaired = section(self.output.stdout, "### Unpaired goals")
        self.assertIn("| `g_lone` | none | `knn-32` `knn-128` | 000 | 111 | candidate | `error` at `knn-32`: "
                      "Hammer failed: stub \\| failure; `not-attempted` at `knn-128`: Hammer failed: stub \\| "
                      "failure | — |", unpaired)
        self.assertIn("0 unpaired goals are reconstructed in every control round and no candidate round, and 1 "
                      "in every candidate round and no control round: see Unpaired goals.",
                      section(self.output.stdout, "## Pair: candidate `cand` against control `ctl`"))
        self.assertIn("`g_cells` (control only: none; candidate only: `knn-128`, where the control has `error` "
                      "at `knn-128`: CoqHammer bug: please report: stub)", unpaired)
        self.assertEqual(summary.differing_cells(self.paired, "ctl", "cand"), [("g_cells", [], ["knn-128"])])

    def test_extra_goals_are_listed_and_in_no_score(self):
        self.assertEqual(summary.extra_goals(self.paired), [("x_extra", ["ctl"], ["ctl"])])
        self.assertTrue(self.paired.successes[("ctl", 1)]["x_extra"])
        self.assertNotIn("x_extra", summary.reconstructed(self.paired, "ctl", 1))
        self.assertNotIn("x_extra", summary.dep_only(self.paired, "ctl", 1))
        self.assertNotIn("x_extra", summary.affected(self.paired, "ctl", "cand").goals)
        self.assertIn("| `x_extra` | ctl | ctl |", section(self.output.stdout, "## Extra goals"))
        self.assertNotIn("x_extra", self.output.stdout.split("## Extra goals")[1].split("\n\n", 3)[3])

    def test_a_list_of_selected_goals_is_the_denominator(self):
        root = self.base / "selected"
        tree = Tree(root, ["g_tie", "g_gain"], [Arm("ctl"), Arm("cand")])
        tree.problem("g_tie")
        tree.problem("g_gain")
        tree.win("ctl", "g_tie", ALL)
        tree.win("cand", "g_tie", ALL)
        tree.win("cand", "g_gain", ALL)
        tree.build()
        endpoint = section(summarize(root).stdout, "## Endpoint")
        self.assertIn("| ctl | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", endpoint)
        self.assertIn("| cand | 2/2 (100.0%) | 2/2 (100.0%) | 2/2 (100.0%) |", endpoint)

    def test_dep_only_needs_every_winning_tactic_marked(self):
        self.assertEqual(summary.dep_only(self.paired, "ctl", 1), {"g_dep"})
        self.assertEqual(summary.dep_only(self.paired, "cand", 1), {"g_dep"})
        self.assertIn("| ctl | 1 | 3 | 1 |", section(self.output.stdout, "## Proof assumptions"))

    def test_the_marker_on_tactics_as_the_plugin_prints_them(self):
        # The names of reconstruction_tactics and directed_batch in
        # src/plugin/hammer_main.ml, as a Success result writes them.
        marked = ["hauto lq: on dep: on", "hauto dep: on", "sauto lq: on dep: on", "sauto dep: on",
                  "sdepinvert x; hauto", "sinvert h; sdepinvert x; qauto", "sdepinvert H0; hauto lq: on"]
        unmarked = ["hauto", "srun (eauto)", "scongruence", "hauto lq: on drew: off", "hauto depth: 6 lq: on",
                    "sinvert h; hauto", "sinvert h; sinvert x; hfcrush", "srun (Reconstr.rreasy)",
                    "hauto brefl: on lq: on drew: off", ""]
        self.assertEqual([t for t in marked if not summary.has_dep_marker(t)], [])
        self.assertEqual([t for t in unmarked if summary.has_dep_marker(t)], [])

    def test_aggregate_capped_time(self):
        # ctl, round 1: 9 goals x 2 cells x 2 provers = 36 scheduled runs.
        # Without a problem: g_none and g_lone (4 each), g_cells knn-128
        # (2): 10 x 10 s.  g_tie knn-32: 2 x 3 s.  g_most knn-128: Timeout
        # 12.5 s capped at 10, and 4 s.  The 22 others: 1 s each.
        ctl = summary.capped_time(self.paired, "ctl", 1)
        self.assertEqual((ctl.generation, ctl.atp, ctl.replay, ctl.total), (5.0, 142.0, 7.0, 154.0))
        # cand, round 1: without a problem g_none (4), 40 s; g_tie knn-32,
        # two tied cells charged the 3 s of ctl's runs; the 30 others,
        # g_loss's run without a replay result included, 1 s each.
        cand = summary.capped_time(self.paired, "cand", 1)
        self.assertEqual((cand.generation, cand.atp, cand.replay, cand.total), (5.0, 76.0, 2.0, 83.0))
        capped = section(self.output.stdout, "### Aggregate capped time")
        self.assertIn("capped at the ATP limit of 10 s", capped)
        self.assertIn("| ctl | 1 | 5.0 | 142.0 | 7.0 | 154.0 |  |", capped)
        self.assertIn("| cand | 1 | 5.0 | 76.0 | 2.0 | 83.0 |  |", capped)
        # ctl, round 3: no Timeout (130 s), and a compilation of 4.5 s.
        self.assertIn("| ctl | 3 | 5.0 | 130.0 | 4.5 | 139.5 |  |", capped)
        self.assertEqual(summary.cost_differences(self.paired, "ctl", "cand"), [-71.0, -54.0, -56.5])
        self.assertIn("The total of the candidate `cand` minus that of the control `ctl`, per round: round 1 -71.0, "
                      "round 2 -54.0, round 3 -56.5 CPU seconds.", capped)

    def test_attempts_and_statuses(self):
        attempts = section(self.output.stdout, "### Reconstruction attempts")
        # cand, round 1: Theorem outputs of g_gain, g_loss (no result),
        # g_inter, g_tie (2), g_most, g_dep (2), g_lone.
        self.assertIn("| cand | 1 | 9 | 8 | 0 | 1 | 88.9% | 0 |", attempts)
        # ctl, round 2: Theorem outputs of g_loss, g_inter, g_tie (2), g_dep
        # (2) and g_most, whose result is a Failure.
        self.assertIn("| ctl | 2 | 7 | 6 | 1 | 0 | 85.7% | 0 |", attempts)
        statuses = section(self.output.stdout, "### ATP statuses")
        self.assertIn("| prover | Theorem | GaveUp | Timeout | none | no problem |", statuses)
        # ctl, knn-128: the six goals with a problem there; g_dep and g_loss
        # proved, g_most's Timeout and output without a status in round 1.
        self.assertIn("| ctl | `knn-128` | eprover | 1 / 1 / 1 | 4 / 5 / 5 | 1 / 0 / 0 | 0 / 0 / 0 | 3 |", statuses)
        self.assertIn("| ctl | `knn-128` | vampire | 1 / 1 / 1 | 4 / 5 / 5 | 0 / 0 / 0 | 1 / 0 / 0 | 3 |", statuses)

    def test_affected_subset_by_cell(self):
        subset = summary.affected(self.paired, "ctl", "cand")
        # g_gain differs in knn-128, g_cells has a cell in cand only; of the
        # 13 cells both arms have, 12 are identical.
        self.assertEqual((subset.goals, subset.identical, subset.shared), (["g_gain", "g_cells"], 12, 13))
        affected = section(self.output.stdout, "### Affected subset")
        self.assertIn("2 of the 8 paired goals (see Pair). Byte-identical cells: 12 of the 13 cells", affected)
        self.assertIn("On the 8 paired goals: the goals of the list with a problem in both arms (in some cell) "
                      "or in neither", self.output.stdout)
        self.assertIn("| ctl | 0/2 (0.0%) | 0/2 (0.0%) | 0/2 (0.0%) |", affected)
        self.assertIn("| cand | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", affected)
        self.assertIn("Within it, stable gains: `g_gain`; stable losses: none.", affected)

    def test_strata(self):
        strata = self.base / "strata.tsv"
        strata.write_text("# goal, labels\ng_gain\tindexed\ng_loss\tindexed\tmutual\n\ng_lone\tmutual\n")
        result = summarize(self.main, "--control", "ctl", "--candidate", "cand", "--strata", str(strata))
        self.assertEqual(result.returncode, 0, result.stderr)
        text = section(result.stdout, "## Strata")
        self.assertIn("| `indexed` | 2 | ctl | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", text)
        self.assertIn("| `mutual` | 2 | cand | 1/2 (50.0%) | 1/2 (50.0%) | 1/2 (50.0%) |", text)
        self.assertIn("| `unlabelled` | 6 | ctl | 2/6 (33.3%) | 3/6 (50.0%) | 2/6 (33.3%) |", text)
        self.assertIn("| `indexed` | 1 | 1 | 0 | `g_gain` | `g_loss` |", text)
        self.assertIn("| `mutual` | 0 | 1 | 0 | none | `g_loss` |", text)
        self.assertLess(text.index("| `mutual` |"), text.index("| `unlabelled` |"))
        for bad, message in (("x_extra\tindexed\n", "'x_extra' is not a goal of the list"),
                             ("g_gain\n", "a goal without a label"),
                             ("g_gain\ta\ng_gain\tb\n", "named twice"),
                             ("g_gain\tunlabelled\n", "the summarizer's own")):
            strata.write_text(bad)
            result = summarize(self.main, "--strata", str(strata))
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertIn(message, result.stderr)

    def test_pair_options_are_validated(self):
        for options in (["--control", "ctl"], ["--candidate", "cand"], ["--control", "ctl", "--candidate", "ctl"],
                        ["--control", "ctl", "--candidate", "nope"]):
            result = summarize(self.main, *options)
            self.assertEqual((result.returncode, result.stdout), (2, ""), options)
        self.assertIn("nope is not an arm", result.stderr)

    def test_no_pair_without_the_options(self):
        text = summarize(self.main).stdout
        self.assertNotIn("## Pair", text)
        self.assertNotIn("Unpaired", text)
        self.assertIn("## Endpoint", text)
        self.assertIn("## Extra goals", text)

    def test_reference_label_and_no_implicit_pair_of_a_legacy_arm(self):
        root = self.base / "legacy"
        tree = Tree(root, ["a", "b"], [Arm("cur", preamble="Set Hammer A. (* x|y *)"),
                                       Arm("old", prefix="/ref", legacy=True)])
        tree.problem("a")
        tree.problem("b", ["old"], text="fof(b, conjecture, $true).\n")
        tree.win("cur", "a", ALL)
        tree.win("old", "a", ALL)
        tree.win("old", "b", ALL)
        tree.run("old", ALL, "knn-32", "vampire", "b", status=layout.CONTRADICTORY_AXIOMS)
        tree.build()
        text = summarize(root).stdout
        self.assertNotIn("## Pair", text)
        self.assertIn("| old (reference) | legacy plugin of `/ref` |", text)
        self.assertIn("| cur | workspace plugin | `Set Hammer A. (* x\\|y *)` | `cur-digest-0` | `0123456789ab` |",
                      text)
        self.assertIn("| old (reference) | 2/2 (100.0%) |", section(text, "## Endpoint"))
        self.assertIn("| old (reference) | 1 | 2 | 2 | 0 | 0 | 100.0% | 1 |",
                      section(text, "### Reconstruction attempts"))
        self.assertIn("| old (reference) | 1 | 5.0 | 8.0 | 2.0 | 15.0 | this arm has a generation time that covers "
                      "every cell its hook writes, not only the cells of the run |",
                      section(text, "### Aggregate capped time"))
        paired = summarize(root, "--control", "old", "--candidate", "cur").stdout
        self.assertIn("## Pair: candidate `cur` against control `old (reference)`", paired)
        self.assertIn("| `b` | `knn-32` `knn-128` | none | 111 | 000 | control |",
                      section(paired, "### Unpaired goals"))
        self.assertIn("1 unpaired goals are reconstructed in every control round and no candidate round, and 0 in "
                      "every candidate round and no control round", paired)
        self.assertIsNone(summary.cost_differences(summary.read_run(root), "old", "cur"))
        self.assertIn("The totals of the pair are not comparable: `old (reference)` has a generation time that "
                      "covers every cell its hook writes, not only the cells of the run.",
                      section(paired, "### Aggregate capped time"))

    def test_an_external_arm_has_no_generation_time(self):
        root = self.base / "external"
        tree = Tree(root, ["a"], [Arm("cur"), Arm("ext", source="/elsewhere", based_on="cur")])
        tree.problem("a")
        tree.win("ext", "a", ALL)
        tree.build()
        text = summarize(root, "--control", "cur", "--candidate", "ext").stdout
        self.assertIn("| ext | external, based on `cur` |  | — | `0123456789ab` |", text)
        capped = section(text, "### Aggregate capped time")
        self.assertIn("| ext | 1 | — | 4.0 | 2.0 | — | this arm has no generation of its own (its problems were "
                      "made elsewhere), so no total |", capped)
        self.assertIn("The totals of the pair are not comparable: `ext` has no generation of its own", capped)
        self.assertIn("| ext | 1/1 (100.0%) |", section(text, "## Endpoint"))

    def test_an_incomplete_directory_is_refused(self):
        for name, damage in (
            ("output", lambda root: layout.output_path(root, "cand", 2, "eprover", "knn-32", "g_gain").unlink()),
            ("result", lambda root: layout.result_path(root, "ctl", 3, "eprover", "knn-32", "g_tie").write_text(
                "Success g_tie eprover-knn-32 hauto\n")),
        ):
            root = main_tree(self.base / f"damaged-{name}").build()
            damage(root)
            result = summarize(root)
            self.assertEqual((result.returncode, result.stdout), (2, ""), name)
            self.assertEqual(len(result.stderr.splitlines()), 1)
            self.assertIn("is not complete", result.stderr)
        result = summarize(self.base)
        self.assertEqual(result.returncode, 2)
        self.assertIn("not a result directory", result.stderr)

    def test_the_incomplete_part_is_named(self):
        root = self.copy("unfinished")
        layout.output_path(root, "cand", 2, "eprover", "knn-32", "g_gain").unlink()
        self.assert_refused(
            summarize(root), f"{root} is not complete: 1 of 186 cells not finished, 0 infrastructure-missing; "
            "not finished: cand round 2 knn-32 eprover g_gain; 1 of 6 replay compilations not finished, "
            f"0 infrastructure-missing; not finished: cand round 2 {SOURCE}; the runner's command completes it")

    def test_problems_sources_and_rows_are_verified(self):
        root = self.copy("problem-changed")
        problem = layout.problems_dir(root, "cand", "knn-32") / "g_tie.p"
        problem.write_text(problem.read_text() + "fof(more, axiom, more).\n")
        sidecar = layout.problems_dir(root, "ctl", "knn-128") / "g_dep.prov"
        sidecar.unlink()
        self.assert_refused(summarize(root), "2 problem or source files of", str(problem), str(sidecar))
        root = self.copy("source-changed")
        source = layout.work_dir(root, "ctl") / "problems" / SOURCE
        source.write_text(source.read_text() + "\n")
        self.assert_refused(summarize(root), "1 problem or source files of", str(source))
        # A problem and its row in problems.tsv changed together: the files
        # agree with the table, the rows of runs.tsv do not.
        root = self.copy("table-changed")
        problem = layout.problems_dir(root, "cand", "knn-128") / "g_dep.p"
        problem.write_text(problem.read_text() + "fof(more, axiom, more).\n")
        rows = [layout.problem_row(row["cell"], problem)
                if (row["cell"], row["goal"]) == ("knn-128", "g_dep") else row
                for row in layout.read_problems(root, "cand")]
        layout.write_tsv(layout.problems_tsv(root, "cand"), layout.PROBLEMS_COLUMNS, rows)
        self.assertIsNone(layout.inconsistency(root, layout.read_manifest(root), layout.Tables({}, {}, {})))
        self.assert_refused(
            summarize(root), f"6 cells of {root} have a last row in runs.tsv whose problem_sha256 is not the sha256 "
            "of their problem in problems.tsv",
            "cand round 1 knn-128 eprover g_dep, cand round 1 knn-128 vampire g_dep")

    def test_a_directory_in_use_by_a_run_is_refused(self):
        with open(self.main / layout.LOCK, "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.assert_refused(summarize(self.main), f"{self.main} is in use by a run")
        # A reader beside another reader.
        with open(self.main / layout.LOCK) as lock:
            fcntl.flock(lock, fcntl.LOCK_SH)
            self.assertEqual(summarize(self.main).returncode, 0)
        root = self.copy("no-lock")
        (root / layout.LOCK).unlink()
        self.assert_refused(summarize(root), f"{root}: no run.lock: not a result directory of the paired runner")

    def test_the_tables_are_read_once(self):
        with mock.patch.object(layout, "read_tsv", wraps=layout.read_tsv) as reader:
            summary.read_run(self.main)
        names = [call.args[0].name for call in reader.call_args_list]
        self.assertEqual((names.count(layout.RUNS), names.count(layout.REPLAYS)), (1, 1))

    def test_malformed_input_is_refused_in_one_line(self):
        manifest = json.loads((self.main / layout.MANIFEST).read_text())
        for name, edit, message in (
            ("json", lambda m: "{", "manifest.json: not JSON: "),
            ("key", lambda m: json.dumps(dict(m, settings={k: v for k, v in m["settings"].items() if k != "atp_time"})),
             "manifest.json: no settings.atp_time: not a manifest the paired runner wrote"),
            ("plugin", lambda m: json.dumps(dict(m, arms=[dict(m["arms"][0], generation=dict(
                m["arms"][0]["generation"], plugin={}))] + m["arms"][1:])),
             "manifest.json: no arms[0].generation.plugin.digest"),
            ("packages", lambda m: json.dumps({k: v for k, v in m.items() if k != "packages"}),
             "manifest.json: no packages: not a manifest the paired runner wrote"),
            ("tracked", lambda m: json.dumps(dict(m, list={"path": m["list"]["path"]})),
             "manifest.json: no list.tracked_unmodified: not a manifest the paired runner wrote"),
        ):
            root = self.copy(f"manifest-{name}")
            (root / layout.MANIFEST).write_text(edit(manifest))
            self.assert_refused(summarize(root), message)
        root = self.copy("no-arm")
        shutil.rmtree(root / "cand")
        self.assert_refused(summarize(root), str(layout.problems_tsv(root, "cand")))
        root = self.copy("no-list")
        (root / layout.LIST_COPY).unlink()
        self.assert_refused(summarize(root), f"{root / layout.LIST_COPY}: No such file or directory")
        strata = self.base / "latin-1.tsv"
        strata.write_bytes("g_gain\tcaf\u00e9\n".encode("latin-1"))
        self.assert_refused(summarize(self.main, "--strata", str(strata)), f"{strata}: not UTF-8")
        self.assert_refused(summarize(self.main, "--strata", str(self.base / "nowhere.tsv")),
                            f"{self.base / 'nowhere.tsv'}: No such file or directory")

    def test_output_is_deterministic_and_the_directory_untouched(self):
        before = tree_state(self.main)
        again = summarize(self.main, "--control", "ctl", "--candidate", "cand")
        self.assertEqual(again.stdout, self.output.stdout)
        self.assertEqual(tree_state(self.main), before)
        self.assertFalse(self.output.stdout.endswith("\n\n"))
        self.assertNotRegex(self.output.stdout, r"[ \t]+\n")


if __name__ == "__main__":
    unittest.main()
