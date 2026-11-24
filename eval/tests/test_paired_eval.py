#!/usr/bin/env python3
"""The paired runner, run-paired-eval.sh, with stubs on PATH: a stub rocq
that plays the hook of the workspace plugin, or that of a legacy plugin when
it is given the -coqlib of a prefix marked legacy, and reports the library
directory of a stub installation; stub provers under all four names that log
their calls and answer in their own format, or crash, linger or misreport
when the problem asks them to; and a stub htimeout that, like the real one,
kills its process group, itself included, when its time is up.  No prover
and no installed plugin is needed."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import fcntl
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

EVAL = Path(__file__).resolve().parents[1]
TOOLS = EVAL / "tools"
RUNNER = EVAL / "run-paired-eval.sh"
sys.path.insert(0, str(TOOLS))

import paired_layout as layout  # noqa: E402
from szs_status import SZS_STATUS_RE  # noqa: E402
from tptp_stats import problem_stats  # noqa: E402

HEX = re.compile(r"[0-9a-f]{64}")

STUB_ROCQ = r'''#!/usr/bin/env python3
import hashlib, json, os, re, sys
args = sys.argv[1:]
coqlib = args[args.index("-coqlib") + 1] if "-coqlib" in args else None
if args == ["--version"]:
    print("The Rocq Prover, version stub")
    sys.exit(0)
if "-where" in args:
    print(coqlib or os.environ.get("STUB_COQLIB", "/nonexistent"))
    sys.exit(0)
legacy = coqlib is not None and os.path.exists(os.path.join(coqlib, "legacy"))
text = open(args[-1]).read()
if "(* stub-fail *)" in text:
    sys.exit(1)
mode = open("coqhammer.opt").read().split()
cells_variable = os.environ.get("COQHAMMER_HOOK_CELLS")
with open(os.environ["STUB_ROCQ_LOG"], "a") as log:
    log.write(json.dumps({"coqlib": coqlib, "cells": cells_variable, "mode": mode,
                          "path0": os.environ["PATH"].split(":")[0]}) + "\n")
ten = [f"{s}-{n}" for s in ("knn", "nbayes") for n in (32, 64, 128, 256, 1024)]
cells = ten if legacy or cells_variable is None else cells_variable.split()
differ = set(re.findall(r"\(\* stub-differ (\S+) \*\)", text))
preamble = hashlib.sha256("".join(re.findall(r"\(\*.*?\*\)", text)).encode()).hexdigest()
for name in re.findall(r'hammer_hook "[^"]*" "([^"]+)"\.', text):
    for cell in cells:
        lines = ["fof('$_lam_1', axiom, ![V]:(happ(c_24__lam__1, V) = cf(V))).",
                 "fof(cell, axiom, p(c" + cell.replace("-", "_2d") + "))."]
        if name in differ:
            lines.append("fof(extra, axiom, p(cextra)).")
        if legacy:
            lines.append("fof(legacy, axiom, p(clegacy)).")
        if mode[1:] == ["intros"]:
            lines.append("fof(intros, axiom, p(cintros)).")
        lines.append("fof('_HAMMER_GOAL', conjecture, p(c" + name + ")).")
        problem = "\n".join(lines) + "\n"
        directory = os.path.join("atp", "problems", cell)
        os.makedirs(directory, exist_ok=True)
        with open(os.path.join(directory, name + ".p"), "w") as out:
            out.write(problem)
        with open(os.path.join(directory, name + ".meta"), "w") as out:
            out.write("d_size=1\n")
        if not legacy and "STUB_NO_PROV" not in os.environ:
            with open(os.path.join(directory, name + ".prov"), "w") as out:
                digest = hashlib.sha256(problem.encode()).hexdigest()
                out.write(f"# sha256 {digest}\n# preamble {preamble}\n")
'''

# The call is logged before anything else, so that a test can wait for it.
# The words of a problem select the behaviour: cburn uses 0.4 s of CPU time,
# cspin runs until the limit, ccrash crashes with nothing on standard
# output, clinger leaves a process of its own session running, ctwo prints
# a second status line, cstarted a status that is not terminal, and cextra
# makes the answer Timeout.  STUB_VARY adds a line that differs at each call.
STUB_PROVER = r'''#!/usr/bin/env bash
name=$(basename "$0")
problem=${!#}
problem=${problem#-file:}
goal=$(basename "$problem" .p)
printf '%s %s %s\n' "$name" "$(readlink -f "$problem")" "$$" >> "$STUB_PROVER_LOG"
if [ "${STUB_HANG_GOAL:-}" = "$goal" ]; then
  exec sleep 1000
fi
if grep -q ccrash "$problem"; then
  echo "Segmentation fault (core dumped)" >&2
  exit 139
fi
if grep -q clinger "$problem"; then
  setsid sleep 600 >&2 &
  echo "$!" >> "${STUB_SLEEPERS:-/dev/null}"
fi
if grep -q cburn "$problem"; then
  python3 -c 'import time
while time.process_time() < 0.4: pass'
fi
if grep -q cspin "$problem"; then
  # E stops at its --cpu-limit; the others run until they are killed.
  limit=1000000
  for arg in "$@"; do
    case $arg in --cpu-limit=*) limit=${arg#*=} ;; esac
  done
  python3 -c 'import sys, time
while time.process_time() < float(sys.argv[1]): pass' "$limit"
fi
status=Theorem
if grep -q cextra "$problem"; then status=Timeout; fi
if grep -q cstarted "$problem"; then status=Started; fi
case $name in
  eprover)
    echo "# Preprocessing class: FSMSSMSSSSSNFFN."
    echo "fof(c_0_0, axiom, p, file('$problem', cell))."
    echo "% SZS status $status" ;;
  vampire)
    echo "% Running in auto input_syntax mode."
    echo "fof(f1,axiom,p,file('$problem',cell))."
    echo "% SZS status $status for $goal" ;;
  z3_tptp)
    echo "% SZS status $status"
    echo "% SZS core cell" ;;
  cvc4)
    echo "% SZS status $status for $goal"
    echo "% SZS output start UnsatCore"
    echo "cell"
    echo "% SZS output end UnsatCore" ;;
esac
if grep -q ctwo "$problem"; then echo "% SZS status Theorem"; fi
if [ -n "${STUB_VARY:-}" ]; then echo "fof(v, axiom, p, file('$problem', n$(date +%N)))."; fi
'''

# htimeout as src/htimeout/htimeout.c has it: a session of its own, the
# command as a child, and on expiry SIGKILL to the whole process group,
# itself included, without waiting for the child.  STUB_HTIMEOUT_SCALE
# shortens the limit.
STUB_HTIMEOUT = r'''#!/usr/bin/env python3
import os, signal, sys
limit = int(sys.argv[1]) * float(os.environ.get("STUB_HTIMEOUT_SCALE", "1"))
os.setsid()
child = os.fork()
if child == 0:
    os.execvp(sys.argv[2], sys.argv[2:])
signal.signal(signal.SIGALRM, lambda *_: os.kill(0, signal.SIGKILL))
signal.setitimer(signal.ITIMER_REAL, limit)
while True:
    pid, status = os.wait()
    if pid == child:
        sys.exit(os.waitstatus_to_exitcode(status) if os.WIFEXITED(status) else 1)
'''

# The runner with module constants replaced: argv[1] is a JSON object of
# names and values, the rest the runner's arguments.
SEAM = r'''import json, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import paired_eval
for name, value in json.loads(sys.argv[2]).items():
    setattr(paired_eval, name, Path(value) if isinstance(getattr(paired_eval, name), Path) else value)
sys.exit(paired_eval.main(sys.argv[3:]))
'''

LIST = "# ./prepare-corpus.sh dependent-slice\n# names: two goals\ndep_cast_compose\ndep_cast_refl\n"
CELLS = "knn-32 knn-128"
ROUNDS = 2
PROVERS = ("eprover", "vampire", "z3", "cvc4")
BINARY = {"eprover": "eprover", "vampire": "vampire", "z3": "z3_tptp", "cvc4": "cvc4"}


def write_executable(path: Path, text: str) -> None:
    path.write_text(text)
    path.chmod(0o755)


def make_installation(root: Path, plugin: str) -> Path:
    """A stub installation of CoqHammer: its Rocq library directory."""
    coqlib = root / "coq"
    for path in (coqlib / "user-contrib" / "Hammer" / "Plugin" / "Hammer.vo",
                 root / "coq-hammer" / "hammer_plugin.cmxs",
                 root / "coq-hammer-tactics" / "hammer_tactics.cmxs"):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(plugin)
    return coqlib


class PairedRunnerTest(unittest.TestCase):
    """One run of three arms (a, b with a preamble that changes the problems
    of dep_cast_refl, and the legacy ref) is made once; each test works on a
    copy of it or on a run of its own."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="paired-eval-test."))
        cls.addClassCleanup(shutil.rmtree, cls.tmp)
        cls.bin = cls.tmp / "bin"
        cls.make_bin(cls.bin)
        cls.coqlib = make_installation(cls.tmp / "install", "workspace plugin\n")
        cls.prefix = cls.tmp / "prefix"
        (cls.prefix / "coq").mkdir(parents=True)
        (cls.prefix / "bin").mkdir()
        (cls.prefix / "coq" / "legacy").touch()
        cls.list = cls.tmp / "list.txt"
        cls.list.write_text(LIST)
        cls.arms = cls.tmp / "arms.tsv"
        cls.arms.write_text(
            "a\t\t\t\n"
            "b\t(* stub-differ dep_cast_refl *)\t\t\n"
            f"ref\t\t{cls.prefix}\tlegacy\n"
        )
        cls.arms_one = cls.tmp / "arms-one.tsv"
        cls.arms_one.write_text("a\t\t\t\n")
        cls.eval_problems = cls.problems_state()
        cls.base = cls.tmp / "base"
        result = cls.run_runner(cls.base, "base")
        if result.returncode != 0:
            raise AssertionError(f"the base run failed:\n{result.stdout}{result.stderr}")
        cls.base_stdout = result.stdout

    @classmethod
    def make_bin(cls, directory: Path) -> None:
        directory.mkdir()
        write_executable(directory / "rocq", STUB_ROCQ)
        write_executable(directory / "stub-prover", STUB_PROVER)
        write_executable(directory / "htimeout", STUB_HTIMEOUT)
        write_executable(directory / "predict", "#!/bin/sh\n")
        for name in BINARY.values():
            (directory / name).symlink_to("stub-prover")

    @staticmethod
    def problems_state():
        path = EVAL / "problems"
        return (path.stat().st_ino, path.stat().st_mtime_ns) if path.exists() else None

    @classmethod
    def run_runner(cls, out: Path, tag: str, *extra: str, **options) -> subprocess.CompletedProcess:
        process = cls.start_runner(out, tag, *extra, **options)
        stdout, stderr = process.communicate(timeout=120)
        return subprocess.CompletedProcess(process.args, process.returncode, stdout, stderr)

    @classmethod
    def start_runner(cls, out: Path, tag: str, *extra: str, arms: Path | None = None,
                     env: dict | None = None, path: Path | None = None,
                     patch: dict | None = None, defaults: bool = True) -> subprocess.Popen:
        """The runner on OUT, with the stubs of PATH (default: the class's)
        and the settings of the base run unless DEFAULTS is false; PATCH
        replaces constants of paired_eval."""
        environment = {
            "PATH": f"{path or cls.bin}:/usr/bin:/bin",
            "HOME": os.environ.get("HOME", "/tmp"),
            "STUB_ROCQ_LOG": str(cls.tmp / f"rocq-{tag}.log"),
            "STUB_PROVER_LOG": str(cls.tmp / f"provers-{tag}.log"),
            "STUB_COQLIB": str(cls.coqlib),
            "STUB_HTIMEOUT_SCALE": "0.1",
            **(env or {}),
        }
        settings = ["--rounds", str(ROUNDS), "--cells", CELLS, "--provers", " ".join(PROVERS),
                    "--atp-time", "1"] if defaults else []
        args = ["--list", str(cls.list), "--arms", str(arms or cls.arms), "--out", str(out),
                *settings, "--jobs", "4", *extra]
        if patch is None:
            argv = [str(RUNNER), *args]
        else:
            argv = [sys.executable, "-B", "-c", SEAM, str(TOOLS), json.dumps(patch), *args]
        return subprocess.Popen(argv, cwd=cls.tmp, env=environment, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def copy_base(self, name: str) -> Path:
        out = self.tmp / name
        shutil.copytree(self.base, out, symlinks=True)
        return out

    def calls(self, tag: str) -> list[list[str]]:
        path = self.tmp / f"provers-{tag}.log"
        return [line.split() for line in path.read_text().splitlines()] if path.exists() else []

    def rocq_calls(self, tag: str) -> list[dict]:
        path = self.tmp / f"rocq-{tag}.log"
        return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []

    def rows(self, out: Path) -> list[dict]:
        return layout.read_tsv(out / layout.RUNS, layout.RUNS_COLUMNS)

    def write_arms(self, name: str, text: str) -> Path:
        path = self.tmp / name
        path.write_text(text)
        return path

    def assert_ties_agree(self, out: Path) -> None:
        """Every tied last row agrees with its source's last row, a finished
        run, and carries its own arm's sidecar hash; every stored output has
        the hash of its row."""
        last = layout.last_runs(out)
        problems = {(arm, row["cell"], row["goal"]): row for arm in {key[0] for key in last}
                    for row in layout.read_problems(out, arm)}
        for row in last.values():
            own = problems[(row["arm"], row["cell"], row["goal"])]
            self.assertEqual(row["prov_sha256"], own["prov_sha256"], row)
            if row["status"] != layout.INFRASTRUCTURE_MISSING:
                self.assertEqual(layout.sha256_file(layout.stored_output(out, row)), row["output_sha256"], row)
            if row["kind"] != "tied":
                self.assertEqual(row["source_arm"], row["arm"], row)
                continue
            source = last[layout.run_key(dict(row, arm=row["source_arm"]))]
            self.assertEqual(source["kind"], "run", row)
            for column in ("problem_sha256", "output_sha256", "status", "cpu_seconds"):
                self.assertEqual(row[column], source[column], (row, column))

    def assert_complete(self, result: subprocess.CompletedProcess, out: Path) -> None:
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("paired run complete", result.stdout.splitlines()[-1])
        self.assert_ties_agree(out)

    def assert_incomplete(self, result: subprocess.CompletedProcess, tail: str) -> None:
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        last = result.stdout.splitlines()[-1]
        self.assertTrue(last.startswith("paired run incomplete"), last)
        self.assertTrue(last.endswith(tail), last)
        self.assertNotIn("Traceback", result.stderr)

    def external_source(self, name: str, problems: dict[str, str], based_on: str = "a",
                        cells: str = CELLS) -> Path:
        source = self.tmp / name
        for cell in cells.split():
            (source / cell).mkdir(parents=True)
            for goal, text in problems.items():
                (source / cell / f"{goal}.p").write_text(text)
        (source / layout.BASED_ON).write_text(based_on + "\n")
        return source

    def run_external(self, name: str, problems: dict[str, str], *extra: str, **options):
        """Arm a and an external arm NAME with PROBLEMS, in one round of
        knn-32: the result, the output directory and the rows of NAME."""
        source = self.tmp / f"{name}-source"
        if not source.exists():
            self.external_source(source.name, problems, cells="knn-32")
        out = self.tmp / name
        result = self.run_runner(out, name, "--external-arm", f"{name}={source}", "--rounds", "1",
                                 "--cells", "knn-32", *extra, arms=self.arms_one, **options)
        return result, out, [row for row in self.rows(out) if row["arm"] == name]

    # -- the base run --------------------------------------------------------

    def test_identical_cell_is_tied_and_run_once(self):
        rows = self.rows(self.base)
        calls = self.calls("base")
        # a and b share the problems of dep_cast_compose; the problems of
        # dep_cast_refl differ in b, and every problem of ref is its own.
        per_round = 2 * 2 * 4 + 1 * 2 * 4 + 2 * 2 * 4
        self.assertEqual(len(calls), ROUNDS * per_round)
        self.assertEqual(len(rows), ROUNDS * 3 * 2 * 2 * 4)
        for row in rows:
            tied = row["arm"] in ("a", "b") and row["goal"] == "dep_cast_compose" \
                and row["arm"] != ("a", "b")[int(row["round"]) - 1]
            self.assertEqual(row["kind"], "tied" if tied else "run", row)
            self.assertEqual(row["source_arm"], ("a", "b")[int(row["round"]) - 1] if tied else row["arm"])
        for prover in BINARY.values():
            compose = [call for call in calls if call[0] == prover and call[1].endswith("/dep_cast_compose.p")]
            self.assertEqual(len(compose), ROUNDS * 2 * 2)  # a or b, and ref; two cells
        for row in rows:
            stored = layout.stored_output(self.base, row)
            self.assertTrue(stored.is_file(), stored)
            self.assertEqual(layout.sha256_file(stored), row["output_sha256"])
            if row["prover"] == "eprover":
                self.assertIn("file('i/f/", stored.read_text())
        self.assertTrue((self.base / "b" / "round2" / "atp" / "o" / "z3-knn-128" / "dep_cast_compose.p").is_file())
        self.assert_ties_agree(self.base)

    def test_each_row_has_the_status_its_prover_printed(self):
        for row in self.rows(self.base):
            expected = "Timeout" if (row["arm"], row["goal"]) == ("b", "dep_cast_refl") else "Theorem"
            self.assertEqual(row["status"], expected, row)
            # The status line of E and Vampire is not the first line of the
            # stored output.
            first = layout.stored_output(self.base, row).read_text().splitlines()[0]
            self.assertEqual(SZS_STATUS_RE.search(first) is None, row["prover"] in ("eprover", "vampire"), row)

    def test_rows_hold_the_hashes_and_the_cpu_of_their_run(self):
        rows = self.rows(self.base)
        problems = {(name, row["cell"], row["goal"]): row
                    for name in ("a", "b", "ref") for row in layout.read_problems(self.base, name)}
        runs = {layout.run_key(row): row for row in rows}
        for row in rows:
            self.assertRegex(row["problem_sha256"], HEX)
            self.assertRegex(row["output_sha256"], HEX)
            self.assertRegex(row["prov_sha256"], HEX if row["arm"] != "ref" else "^absent$")
            self.assertGreaterEqual(float(row["cpu_seconds"]), 0.0)
            own = problems[(row["arm"], row["cell"], row["goal"])]
            self.assertEqual(row["problem_sha256"], own["sha256"])
            self.assertEqual(row["prov_sha256"], own["prov_sha256"])
            source = runs[(row["source_arm"], int(row["round"]), row["cell"], row["prover"], row["goal"])]
            self.assertEqual(source["kind"], "run")
            for column in ("problem_sha256", "output_sha256", "status", "cpu_seconds"):
                self.assertEqual(row[column], source[column], (row, column))
        # The problems of a and b for dep_cast_compose are equal and their
        # sidecars differ (the preambles do): a tied row carries its own
        # sidecar hash, not that of the run it copied.
        tied = [row for row in rows if row["kind"] == "tied"]
        self.assertTrue(tied)
        for row in tied:
            source = runs[(row["source_arm"], int(row["round"]), row["cell"], row["prover"], row["goal"])]
            self.assertNotEqual(row["prov_sha256"], source["prov_sha256"])

    def test_rounds_rotate_the_order_of_the_arms(self):
        self.assertIn("round 1: order a b ref;", self.base_stdout)
        self.assertIn("round 2: order b ref a;", self.base_stdout)

    def test_generation_passes_the_cells_and_selects_the_plugin(self):
        calls = self.rocq_calls("base")
        self.assertEqual(len(calls), 3)
        workspace = [call for call in calls if call["coqlib"] is None]
        self.assertEqual([call["cells"] for call in workspace], [CELLS, CELLS])
        self.assertTrue(all(call["mode"] == ["gen-atp"] for call in calls))
        (legacy,) = [call for call in calls if call["coqlib"] is not None]
        self.assertEqual(legacy["coqlib"], str(self.prefix / "coq"))
        self.assertIsNone(legacy["cells"])
        self.assertEqual(legacy["path0"], str(self.prefix / "bin"))
        self.assertEqual(self.problems_state(), self.eval_problems)
        self.assertTrue((self.base / "a" / "work" / "problems").is_dir())
        self.assertEqual((self.base / layout.LIST_COPY).read_text(), LIST)
        manifest = layout.read_manifest(self.base)
        self.assertEqual(manifest["settings"]["cells"], CELLS.split())
        self.assertEqual(layout.manifest_rounds(manifest), ROUNDS)
        self.assertEqual(manifest["list"]["sha256"], layout.sha256_file(self.list))
        self.assertFalse(manifest["list"]["tracked_unmodified"])
        self.assertTrue(manifest["cells_env"]["tracked_unmodified"])
        binaries = manifest["settings"]["binaries"]
        self.assertEqual(sorted(binaries), sorted(["htimeout", *BINARY.values()]))
        self.assertEqual(binaries["vampire"]["path"], str(self.bin / "stub-prover"))
        self.assertEqual(binaries["htimeout"]["sha256"], layout.sha256_file(self.bin / "htimeout"))
        plugins = {}
        for entry in manifest["arms"]:
            generation = entry["generation"]
            self.assertGreater(generation["wall_seconds"], 0)
            self.assertGreater(generation["cpu_seconds"], 0)
            self.assertEqual(generation["problems"], 4)
            self.assertIsInstance(generation["worktree_modified"], bool)
            self.assertEqual(generation["coqhammer_environment"]["COQHAMMER_HOOK_PREAMBLE"],
                             entry["definition"]["preamble"])
            plugin = generation["plugin"]
            self.assertEqual(plugin["rocq_version"], "The Rocq Prover, version stub")
            plugins[entry["definition"]["name"]] = plugin
        self.assertEqual(plugins["a"], plugins["b"])
        self.assertEqual((plugins["a"]["coqlib"], plugins["a"]["files"], plugins["a"]["missing"]),
                         (str(self.coqlib), 4, []))
        self.assertEqual(plugins["ref"]["missing"], ["Hammer", "coq-hammer", "coq-hammer-tactics"])
        self.assertNotEqual(plugins["ref"]["digest"], plugins["a"]["digest"])

    def test_legacy_arm_keeps_only_the_requested_cells(self):
        cells = sorted(path.name for path in (self.base / "ref" / "problems").iterdir())
        self.assertEqual(cells, sorted(CELLS.split()))
        for cell in cells:
            files = sorted(path.name for path in (self.base / "ref" / "problems" / cell).iterdir())
            self.assertEqual(files, ["dep_cast_compose.meta", "dep_cast_compose.p",
                                     "dep_cast_refl.meta", "dep_cast_refl.p"])
            self.assertIn(f"p(c{cell.replace('-', '_2d')})",
                          (self.base / "ref" / "problems" / cell / "dep_cast_refl.p").read_text())
        rows = layout.read_problems(self.base, "ref")
        self.assertEqual(sorted((row["cell"], row["goal"]) for row in rows),
                         sorted((cell, goal) for cell in CELLS.split()
                                for goal in ("dep_cast_compose", "dep_cast_refl")))
        self.assertTrue(all(row["prov_sha256"] == layout.ABSENT for row in rows))
        self.assertFalse((self.base / "ref" / "work" / "atp").exists())

    def test_legacy_arm_refuses_the_introduced_mode(self):
        result = self.run_runner(self.tmp / "intros-legacy", "intros-legacy", "--mode", "intros")
        self.assertEqual(result.returncode, 2)
        self.assertIn("--mode intros is refused for a legacy arm", result.stderr)
        self.assertFalse((self.tmp / "intros-legacy").exists())

    def test_introduced_mode_generates_with_intros(self):
        out = self.tmp / "intros"
        result = self.run_runner(out, "intros", "--mode", "intros", "--only-generate", arms=self.arms_one)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines()[-1], f"paired run generated: {out}")
        self.assertEqual([call["mode"] for call in self.rocq_calls("intros")], [["gen-atp", "intros"]])
        self.assertFalse((out / layout.RUNS).exists())
        self.assertEqual(self.calls("intros"), [])

    def test_workspace_arm_without_sidecars_fails_its_generation(self):
        out = self.tmp / "no-prov"
        result = self.run_runner(out, "no-prov", "--only-generate", arms=self.arms_one,
                                 env={"STUB_NO_PROV": "1"})
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("has no provenance sidecar", result.stderr)
        self.assertIsNone(layout.read_manifest(out)["arms"][0]["generation"])

    # -- settings ------------------------------------------------------------

    def test_defaults_come_from_cells_env_and_light_selects_its_provers(self):
        cells_env = self.tmp / "cells.env"
        cells_env.write_text('CELLS="knn-128"\nPROVERS="z3 cvc4"\nPROVERS_LIGHT="eprover vampire"\n'
                             "ATP_TIME=2\nROUNDS=1\n")
        patch = {"CELLS_ENV": str(cells_env)}
        out = self.tmp / "defaults"
        result = self.run_runner(out, "defaults", arms=self.arms_one, patch=patch, defaults=False)
        self.assert_complete(result, out)
        manifest = layout.read_manifest(out)
        self.assertEqual((manifest["settings"]["cells"], manifest["settings"]["provers"],
                          manifest["settings"]["atp_time"], layout.manifest_rounds(manifest)),
                         (["knn-128"], ["z3", "cvc4"], 2, 1))
        self.assertEqual(manifest["cells_env"]["sha256"], layout.sha256_file(cells_env))
        self.assertEqual(sorted({call[0] for call in self.calls("defaults")}), ["cvc4", "z3_tptp"])
        self.assertEqual(len(self.rows(out)), 2 * 2)
        out = self.tmp / "light"
        result = self.run_runner(out, "light", "--provers", "light", arms=self.arms_one, patch=patch,
                                 defaults=False)
        self.assert_complete(result, out)
        self.assertEqual(layout.read_manifest(out)["settings"]["provers"], ["eprover", "vampire"])
        self.assertEqual(sorted({call[0] for call in self.calls("light")}), ["eprover", "vampire"])

    def test_resume_refuses_other_settings_and_a_changed_arm(self):
        out = self.copy_base("refused")
        manifest = (out / layout.MANIFEST).read_text()
        changed = self.write_arms("arms-changed.tsv", "a\tSet Hammer Debug.\t\t\n")
        for extra, arms, message in (
            (("--atp-time", "2"), None, "atp_time"),
            (("--provers", "eprover"), None, "provers"),
            (("--cells", "knn-32"), None, "cells"),
            (("--mode", "intros"), self.arms_one, "mode"),
            (("--rounds", "1"), None, "has 2 rounds, this command asks for 1"),
            ((), changed, "arm a of"),
        ):
            with self.subTest(message=message):
                result = self.run_runner(out, "refused", *extra, arms=arms)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(message, result.stderr)
        other = self.tmp / "other-list.txt"
        other.write_text(LIST + "dep_eq_rect_refl\n")
        argv = [str(RUNNER), "--list", str(other), "--arms", str(self.arms), "--out", str(out),
                "--cells", CELLS, "--provers", " ".join(PROVERS), "--atp-time", "1"]
        result = subprocess.run(argv, capture_output=True, text=True,
                                env={**os.environ, "PATH": f"{self.bin}:/usr/bin:/bin"})
        self.assertEqual(result.returncode, 2)
        self.assertIn("list_sha256", result.stderr)
        self.assertEqual((out / layout.MANIFEST).read_text(), manifest)
        self.assertEqual(self.calls("refused"), [])

    def test_arm_names_of_the_runners_own_files_are_refused(self):
        for name in sorted(layout.RUN_FILES):
            with self.subTest(name=name):
                arms = self.write_arms("arms-reserved.tsv", f"{name}\t\t\t\n")
                result = self.run_runner(self.tmp / "reserved", "reserved", arms=arms)
                self.assertEqual(result.returncode, 2)
                self.assertIn("the runner's own files", result.stderr)
                self.assertFalse((self.tmp / "reserved").exists())

    def test_a_changed_prover_or_htimeout_is_refused(self):
        bin_dir = self.tmp / "bin-changing"
        self.make_bin(bin_dir)
        out = self.tmp / "changing"
        provers = ("--provers", "eprover vampire", "--only-generate")
        result = self.run_runner(out, "changing", *provers, arms=self.arms_one, path=bin_dir)
        self.assertEqual(result.returncode, 0, result.stderr)
        for name in ("htimeout", "stub-prover"):
            with self.subTest(binary=name):
                original = (bin_dir / name).read_text()
                (bin_dir / name).write_text(original + "# changed\n")
                result = self.run_runner(out, "changing", *provers, arms=self.arms_one, path=bin_dir)
                (bin_dir / name).write_text(original)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(f"was run with {'eprover' if name == 'stub-prover' else name} ",
                              result.stderr)
        result = self.run_runner(out, "changing", *provers, arms=self.arms_one, path=bin_dir)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_workspace_arm_of_another_plugin_is_refused(self):
        coqlib = make_installation(self.tmp / "install-changing", "workspace plugin\n")
        out = self.tmp / "plugin"
        env = {"STUB_COQLIB": str(coqlib)}
        result = self.run_runner(out, "plugin", "--only-generate", arms=self.arms_one, env=env)
        self.assertEqual(result.returncode, 0, result.stderr)
        (coqlib.parent / "coq-hammer" / "hammer_plugin.cmxs").write_text("another build\n")
        arms = self.write_arms("arms-plugin.tsv", "a\t\t\t\nc\tSet Hammer Debug.\t\t\n")
        result = self.run_runner(out, "plugin", "--only-generate", arms=arms, env=env)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("arm c: the plugin of the workspace", result.stderr)
        self.assertIn("two builds are compared through arms with an install prefix", result.stderr)
        self.assertEqual([entry["definition"]["name"] for entry in layout.read_manifest(out)["arms"]], ["a"])

    def test_a_second_invocation_on_the_directory_is_refused(self):
        out = self.copy_base("locked")
        with open(out / layout.LOCK, "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            result = self.run_runner(out, "locked")
        self.assertEqual(result.returncode, 2)
        self.assertIn(f"{out} is in use by another invocation", result.stderr)
        self.assertEqual(self.calls("locked"), [])
        result = self.run_runner(out, "locked")
        self.assert_complete(result, out)

    # -- problems.tsv --------------------------------------------------------

    HAND_MADE = (
        "% a comment cfake(cfake)\n"
        "fof('$_lam_3', axiom, ![V_24X1]:(happ(c_24__lam__3, V_24X1) = cf(V_24X1, ca))).\n"
        "fof('$tdef_c', axiom, ![V_24Y]:(c_24__type__7___24t(V_24Y) <=> t(V_24Y, c_24__type__7))).\n"
        "fof(ax2, axiom, (p(c_24__fix__9__f___24a2(ca, cb)) & $true)).\n"
        "fof('x,y(', axiom, p(c_24__typeof__x)).\n"
        "fof('_HAMMER_GOAL', conjecture, ~ (cf(ca, cb) = ca)).\n"
    )

    def test_problem_statistics_of_a_hand_made_problem(self):
        stats = problem_stats(self.HAND_MADE)
        self.assertEqual(stats.formulas, 5)
        # $_lam_3, $_type_7 (as a constant and as the type predicate
        # c_24__type__7___24t) and $_fix_9_f (applied at two arguments);
        # $_typeof_x is not lifted.
        self.assertEqual(stats.lifted_symbols, 3)
        # 0: c_24__lam__3 ca cb c_24__type__7 c_24__typeof__x;
        # 1: c_24__type__7___24t p; 2: happ cf t c_24__fix__9__f___24a2.
        self.assertEqual(stats.symbols_by_arity, {0: 5, 1: 2, 2: 4})
        self.assertEqual(stats.symbols_by_arity_text(), "0:5 1:2 2:4")

    def test_external_arm_problems_and_its_source(self):
        source = self.external_source("hand-made", {"hand": self.HAND_MADE})
        out = self.copy_base("external")
        result = self.run_runner(out, "external", "--external-arm", f"x={source}")
        self.assert_complete(result, out)
        rows = layout.read_problems(out, "x")
        self.assertEqual(len(rows), 2)
        for row in rows:
            self.assertEqual(row["goal"], "hand")
            self.assertEqual(row["sha256"], layout.sha256_file(source / row["cell"] / "hand.p"))
            self.assertEqual(row["prov_sha256"], layout.ABSENT)
            self.assertEqual(int(row["bytes"]), len(self.HAND_MADE.encode()))
            self.assertEqual((row["formulas"], row["lifted_symbols"], row["symbols_by_arity"]),
                             ("5", "3", "0:5 1:2 2:4"))
        self.assertEqual((out / "x" / layout.BASED_ON).read_text(), "a\n")
        self.assertEqual(len(self.calls("external")), ROUNDS * 2 * 4)
        self.assertEqual(self.rows(out)[:len(self.rows(self.base))], self.rows(self.base))
        # A changed source is a changed definition; a source that is gone
        # was needed only for the copy.
        (source / "knn-32" / "hand.p").write_text(self.HAND_MADE + "fof(more, axiom, p(cmore)).\n")
        result = self.run_runner(out, "external", "--external-arm", f"x={source}")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"external arm x: the problems of {source} changed", result.stderr)
        shutil.rmtree(source)
        result = self.run_runner(out, "external-gone", "--external-arm", f"x={source}")
        self.assert_complete(result, out)
        self.assertEqual(self.calls("external-gone"), [])

    def test_problems_are_verified_when_a_directory_is_opened(self):
        out = self.copy_base("verified")
        result = self.run_runner(out, "verified")
        self.assert_complete(result, out)
        self.assertIn("verified the problems of 3 arms in", result.stdout)
        problem = layout.problems_dir(out, "b", "knn-32") / "dep_cast_refl.p"
        problem.write_text(problem.read_text() + "fof(more, axiom, p(cmore)).\n")
        (layout.problems_dir(out, "a", "knn-128") / "dep_cast_compose.prov").unlink()
        (layout.problems_dir(out, "ref", "knn-128") / "dep_cast_compose.prov").write_text("new\n")
        result = self.run_runner(out, "verified")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("3 problem files", result.stderr)
        for path in (problem, layout.problems_dir(out, "a", "knn-128") / "dep_cast_compose.prov",
                     layout.problems_dir(out, "ref", "knn-128") / "dep_cast_compose.prov"):
            self.assertIn(str(path), result.stderr)
        self.assertEqual(self.calls("verified"), [])

    # -- resuming ------------------------------------------------------------

    def test_interrupted_run_resumes_with_the_missing_cells_only(self):
        out = self.tmp / "interrupted"
        arms = self.write_arms("arms-ab.tsv", "a\t\t\t\nb\t(* stub-differ dep_cast_refl *)\t\t\n")
        process = self.start_runner(out, "interrupted", arms=arms,
                                    env={"STUB_HANG_GOAL": "dep_cast_refl"})
        log = self.tmp / "provers-interrupted.log"
        deadline = time.monotonic() + 60
        hung = None
        while hung is None and time.monotonic() < deadline:
            time.sleep(0.05)
            calls = self.calls("interrupted")
            hung = next((call for call in calls if call[1].endswith("/dep_cast_refl.p")), None)
        self.assertIsNotNone(hung, log)
        time.sleep(0.2)
        process.send_signal(signal.SIGTERM)
        stdout, stderr = process.communicate(timeout=30)
        self.assert_incomplete(subprocess.CompletedProcess(process.args, process.returncode, stdout, stderr),
                               "interrupted; the same command resumes it")
        # The prover processes of the run are gone.
        for call in self.calls("interrupted"):
            with self.assertRaises(ProcessLookupError):
                os.kill(int(call[2]), 0)
        before = self.rows(out)
        self.assertTrue(all(row["goal"] != "dep_cast_refl" or row["kind"] == "tied" for row in before))
        result = self.run_runner(out, "resumed", arms=arms)
        self.assert_complete(result, out)
        after = self.rows(out)
        self.assertEqual(after[:len(before)], before)
        finished = {layout.run_key(row) for row in before}
        new = after[len(before):]
        self.assertFalse(finished & {layout.run_key(row) for row in new})
        self.assertEqual(len(finished) + len(new), ROUNDS * 2 * 2 * 2 * 4)
        self.assertEqual(len(self.calls("resumed")), sum(row["kind"] == "run" for row in new))
        self.assertEqual(len(self.calls("resumed")) + sum(row["kind"] == "run" for row in before),
                         ROUNDS * (2 * 2 * 4 + 1 * 2 * 4))

    def test_finished_run_is_not_rerun_and_the_disk_confirms_the_rows(self):
        out = self.copy_base("resume")
        result = self.run_runner(out, "resume-again")
        self.assert_complete(result, out)
        self.assertEqual(self.calls("resume-again"), [])
        self.assertEqual(self.rows(out), self.rows(self.base))
        rows = self.rows(out)
        # A stored output that was lost, an output whose row was never
        # appended, and a partial last line: each such cell is run again.
        lost = next(row for row in rows if row["arm"] == "ref" and row["kind"] == "run")
        layout.stored_output(out, lost).unlink()
        text = (out / layout.RUNS).read_text()
        last_line = text.splitlines()[-1]
        unrecorded = dict(zip(layout.RUNS_COLUMNS, last_line.split("\t")))
        self.assertEqual(unrecorded["kind"], "run")
        (out / layout.RUNS).write_text(text[:-len(last_line) - 1] + "ref\t2\tknn")
        result = self.run_runner(out, "repaired")
        self.assert_complete(result, out)
        self.assertIn("dropping the partial last line", result.stdout)
        rerun = self.rows(out)[len(rows) - 1:]
        self.assertEqual({layout.run_key(row) for row in rerun}, {layout.run_key(lost), layout.run_key(unrecorded)})
        self.assertEqual(len(self.calls("repaired")), 2)

    def test_a_tied_row_follows_its_source_when_the_source_is_run_again(self):
        out = self.copy_base("retied")
        before = layout.last_runs(out)
        tied = [row for row in before.values() if row["kind"] == "tied" and row["cell"] == "knn-32"
                and row["prover"] == "eprover"]
        self.assertEqual(len(tied), 2)  # b in round 1, a in round 2
        sources = [before[layout.run_key(dict(row, arm=row["source_arm"]))] for row in tied]
        layout.stored_output(out, sources[0]).write_text("corrupted\n")
        layout.stored_output(out, sources[1]).unlink()
        result = self.run_runner(out, "retied", env={"STUB_VARY": "1"})
        self.assert_complete(result, out)
        self.assertEqual(len(self.calls("retied")), 2)
        after = layout.last_runs(out)
        self.assertEqual(len(self.rows(out)), len(self.rows(self.base)) + 4)
        for row, source in zip(tied, sources):
            new_source = after[layout.run_key(source)]
            new_tied = after[layout.run_key(row)]
            self.assertEqual(new_source["kind"], "run")
            self.assertNotEqual(new_source["output_sha256"], source["output_sha256"])
            self.assertEqual(new_tied["kind"], "tied")
            for column in ("problem_sha256", "output_sha256", "status", "cpu_seconds"):
                self.assertEqual(new_tied[column], new_source[column], column)
            self.assertEqual(layout.stored_output(out, new_tied).read_bytes(),
                             layout.stored_output(out, new_source).read_bytes())

    def test_added_arm_runs_alone(self):
        out = self.copy_base("added")
        arms = self.write_arms("arms-added.tsv", self.arms.read_text()
                               + "c\t(* stub-differ dep_cast_compose *)\t\t\n")
        result = self.run_runner(out, "added", arms=arms)
        self.assert_complete(result, out)
        base_rows = self.rows(self.base)
        rows = self.rows(out)
        self.assertEqual(rows[:len(base_rows)], base_rows)
        new = rows[len(base_rows):]
        self.assertTrue(all(row["arm"] == "c" for row in new))
        self.assertEqual(len(new), ROUNDS * 2 * 2 * 4)
        # c differs from a on dep_cast_compose only; its dep_cast_refl cells
        # are those of a.
        for row in new:
            self.assertEqual(row["kind"], "run" if row["goal"] == "dep_cast_compose" else "tied")
            if row["kind"] == "tied":
                self.assertEqual(row["source_arm"], "a")
        self.assertEqual(len(self.calls("added")), ROUNDS * 2 * 4)
        self.assertEqual(len(self.rocq_calls("added")), 1)
        self.assertEqual(layout.read_manifest(out)["arms"][-1]["definition"]["name"], "c")

    def test_added_arm_equal_to_a_finished_arm_runs_no_prover(self):
        out = self.copy_base("added-equal")
        arms = self.write_arms("arms-equal.tsv", "d\t\t\t\n")
        result = self.run_runner(out, "added-equal", arms=arms)
        self.assert_complete(result, out)
        self.assertEqual(self.calls("added-equal"), [])
        base = {layout.run_key(row): row for row in self.rows(self.base)}
        new = self.rows(out)[len(base):]
        self.assertEqual(len(new), ROUNDS * 2 * 2 * 4)
        for row in new:
            self.assertEqual((row["arm"], row["kind"]), ("d", "tied"))
            source = base[(row["source_arm"], int(row["round"]), row["cell"], row["prover"], row["goal"])]
            self.assertEqual(source["kind"], "run")
            self.assertIn(source["arm"], ("a", "b"))
            for column in ("problem_sha256", "output_sha256", "status", "cpu_seconds"):
                self.assertEqual(row[column], source[column])

    def test_more_rounds_extend_the_run(self):
        out = self.copy_base("extended")
        result = self.run_runner(out, "extended", "--rounds", "3")
        self.assert_complete(result, out)
        self.assertEqual(layout.manifest_rounds(layout.read_manifest(out)), 3)
        self.assertIn("round 3: order ref a b;", result.stdout)
        new = self.rows(out)[len(self.rows(self.base)):]
        self.assertEqual({row["round"] for row in new}, {"3"})
        self.assertEqual(len(new), 3 * 2 * 2 * 4)
        self.assertIn("paired run complete: ", result.stdout)
        self.assertIn(f"{3 * 3 * 2 * 2 * 4} cells of 3 arms in 3 rounds", result.stdout)

    def test_an_unfinished_generation_does_not_bind_its_arm(self):
        out = self.tmp / "unbound"
        arms = self.write_arms("arms-unbound.tsv", "a\t\t\t\ny\t(* stub-fail *)\t\t\n"
                               "z\t(* stub-fail *)\t\t\n")
        result = self.run_runner(out, "unbound", "--only-generate", arms=arms)
        self.assert_incomplete(result, "stopped by the error above")
        self.assertTrue((out / "y").is_dir())
        arms = self.write_arms("arms-bound.tsv", "a\t\t\t\nz\t(* other *)\t\t\n")
        result = self.run_runner(out, "unbound", "--only-generate", arms=arms)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("arm z: its generation never finished; it takes the definition", result.stdout)
        self.assertIn("arm y: its generation never finished and this command does not name it", result.stdout)
        manifest = layout.read_manifest(out)
        self.assertEqual([(entry["definition"]["name"], entry["definition"]["preamble"])
                          for entry in manifest["arms"]], [("a", ""), ("z", "(* other *)")])
        self.assertFalse((out / "y").exists())

    # -- broken runs ---------------------------------------------------------

    def test_missing_prover_is_infrastructure_missing_until_rerun(self):
        partial = self.tmp / "bin-without-vampire"
        partial.mkdir()
        for path in self.bin.iterdir():
            if path.name != "vampire":
                (partial / path.name).symlink_to(path.resolve())
        out = self.tmp / "missing"
        result = self.run_runner(out, "missing", arms=self.arms_one, path=partial)
        self.assert_incomplete(result, "the same command runs the unfinished cells again")
        self.assertIn("8 of 32 cells not finished, 8 infrastructure-missing (a round 1 knn-32 vampire "
                      "dep_cast_compose, ", result.stdout)
        rows = self.rows(out)
        self.assertEqual({row["status"] for row in rows if row["prover"] == "vampire"},
                         {layout.INFRASTRUCTURE_MISSING})
        self.assertNotIn("vampire", {call[0] for call in self.calls("missing")})
        self.assertIsNone(layout.read_manifest(out)["settings"]["binaries"]["vampire"])
        result = self.run_runner(out, "missing-rerun", arms=self.arms_one)
        self.assert_complete(result, out)
        self.assertEqual({call[0] for call in self.calls("missing-rerun")}, {"vampire"})
        self.assertEqual(len(self.calls("missing-rerun")), ROUNDS * 2 * 2)
        self.assertEqual(layout.read_manifest(out)["settings"]["binaries"]["vampire"]["path"],
                         str(self.bin / "stub-prover"))

    def test_a_broken_prover_run_is_infrastructure_missing(self):
        problems = {
            "crash": "fof(a, axiom, p(ccrash)).\n",
            "two": "fof(a, axiom, p(ctwo)).\n",
            "started": "fof(a, axiom, p(cstarted)).\n",
        }
        result, out, rows = self.run_external("broken", problems)
        self.assert_incomplete(result, "the same command runs the unfinished cells again")
        self.assertIn("12 of 20 cells not finished, 12 infrastructure-missing (broken round 1 knn-32 "
                      "eprover crash, ", result.stdout)
        self.assertEqual(len(rows), 3 * 4)
        for row in rows:
            self.assertEqual(row["status"], layout.INFRASTRUCTURE_MISSING, row)
            self.assertFalse(layout.stored_output(out, row).exists())
            log = layout.run_log_path(out, "broken", 1, row["prover"], "knn-32", row["goal"]).read_text()
            self.assertTrue(log.startswith("== "), log)
            self.assertIn(layout.INFRASTRUCTURE_MISSING, log.splitlines()[0])
            if row["goal"] == "crash":
                self.assertIn("Segmentation fault", log)
            else:
                self.assertIn("-- the output of the run:", log)
        # A prover that breaks on a problem every time keeps the run
        # incomplete, and its logs keep every attempt.
        result, out, rows = self.run_external("broken", problems)
        self.assert_incomplete(result, "the same command runs the unfinished cells again")
        log = layout.run_log_path(out, "broken", 1, "vampire", "knn-32", "crash").read_text()
        self.assertEqual(log.count("Segmentation fault"), 2)

    def test_a_lingering_process_is_killed_and_the_run_finishes(self):
        sleepers = self.tmp / "sleepers"
        start = time.monotonic()
        result, out, rows = self.run_external("linger", {"linger": "fof(a, axiom, p(clinger)).\n"},
                                              env={"STUB_SLEEPERS": str(sleepers)})
        self.assertLess(time.monotonic() - start, 20)
        self.assert_complete(result, out)
        self.assertEqual({row["status"] for row in rows}, {"Theorem"})
        pids = [int(pid) for pid in sleepers.read_text().split()]
        self.assertEqual(len(pids), 4)
        for pid in pids:
            with self.assertRaises(ProcessLookupError):
                os.kill(pid, 0)
        for row in rows:
            log = layout.run_log_path(out, "linger", 1, row["prover"], "knn-32", "linger").read_text()
            self.assertIn("-- measure-cpu.py: 1 processes were still running", log)

    def test_a_hung_run_is_stopped_by_the_backstop(self):
        out = self.tmp / "hung"
        result = self.run_runner(out, "hung", "--rounds", "1", "--cells", "knn-32", "--provers",
                                 "eprover vampire", arms=self.arms_one,
                                 env={"STUB_HANG_GOAL": "dep_cast_refl"},
                                 patch={"BACKSTOP_MIN_SECONDS": 0, "BACKSTOP_FACTOR": 2})
        self.assert_incomplete(result, "the same command runs the unfinished cells again")
        last = layout.last_runs(out)
        self.assertEqual(last[("a", 1, "knn-32", "eprover", "dep_cast_refl")]["status"],
                         layout.INFRASTRUCTURE_MISSING)
        # htimeout kills the hung Vampire: an empty output, a result.
        self.assertEqual(last[("a", 1, "knn-32", "vampire", "dep_cast_refl")]["status"], layout.NO_STATUS)
        log = layout.run_log_path(out, "a", 1, "eprover", "knn-32", "dep_cast_refl").read_text()
        self.assertIn("the command had not exited after 2 s of wall time", log)

    def test_an_error_ends_in_a_verdict(self):
        out = self.copy_base("unwritable")
        (out / layout.RUNS).chmod(0o444)
        result = self.run_runner(out, "unwritable")
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn(f"run-paired-eval.sh: {out / layout.RUNS}: Permission denied", result.stderr)

    # -- CPU time ------------------------------------------------------------

    def test_cpu_time_covers_the_process_tree_and_killed_provers(self):
        result, out, rows = self.run_external("burners", {
            "burn": "fof(a, axiom, p(cburn)).\n",
            "spin": "fof(a, axiom, p(cspin)).\n",
        }, env={"STUB_HTIMEOUT_SCALE": str(1 / 6)})
        self.assert_complete(result, out)
        self.assertEqual(len(rows), 2 * 4)
        for row in rows:
            cpu = float(row["cpu_seconds"])
            if row["goal"] == "burn":
                # 0.4 s of the burner, plus the start of the stubs and make.
                self.assertGreaterEqual(cpu, 0.4, row)
                self.assertLess(cpu, 0.8, row)
                self.assertEqual(row["status"], "Theorem")
            else:
                # E stops at its CPU limit of 1 s.  htimeout kills the other
                # spinning provers after 1 s of wall time, and itself with
                # them, before they print anything: a result without a
                # status, whose time is still counted.
                self.assertGreaterEqual(cpu, 0.5, row)
                self.assertLess(cpu, 1.5, row)
                self.assertEqual(row["status"], "Theorem" if row["prover"] == "eprover" else layout.NO_STATUS)


if __name__ == "__main__":
    unittest.main()
