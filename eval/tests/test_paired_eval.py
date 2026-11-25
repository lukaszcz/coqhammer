#!/usr/bin/env python3
"""The paired runner, run-paired-eval.sh, with stubs on PATH: a stub rocq
that plays the hook of the workspace plugin in gen-atp and reconstr mode, or
that of a legacy plugin when it is given the -coqlib of a prefix marked
legacy, and reports the library directory of a stub installation; stub
provers under all four names that log their calls and answer in their own
format, or crash, linger or misreport when the problem asks them to; and a
stub htimeout that, like the real one, kills its process group, itself
included, when its time is up.  No prover and no installed plugin is
needed."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import fcntl
import hashlib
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

# In reconstr mode the stub replays, as the hook does, each output of
# atp/o/<prover>-<cell>/<name>.p relative to its working directory that
# reports a status its plugin replays (a legacy one: Theorem only), unless
# out/<prover>-<cell>/<name>.out exists: Failure for CVC4, Success otherwise,
# with the tactic stub-tactic, followed by the first 12 digits of the sha256
# of the output when STUB_TACTIC_DIGEST is set.  It prints the hook's lines:
# "Processing theorem" for each goal, "Reconstructing theorem" for each
# attempt and its result line.  Regular expressions select other behaviours:
# on the working directory, STUB_REPLAY_FAIL fails, STUB_REPLAY_HANG hangs,
# STUB_REPLAY_SLOW sleeps 0.6 s and burns 0.3 s of CPU time; on a goal,
# STUB_REPLAY_SKIP makes no attempt and STUB_REPLAY_EXTRA prints an attempt
# of an output of nbayes-1024 too; on "<goal> <prover>-<cell>",
# STUB_REPLAY_RAISE prints the hook's error notice instead of a result,
# STUB_REPLAY_KILL prints nothing more, as a killed child would, and
# STUB_REPLAY_WRONG writes a result that names another goal.  With
# STUB_REPLAY_PEAK, a file, it counts the compilations running at once there
# ("<running> <peak>").  In gen-atp mode it prints the hook's lines too, but
# for a legacy plugin, whose log is left without them: "Processing theorem"
# for each goal and "Parameters: <cell>" before each cell; it runs the
# predict of PATH once, and when that fails prints the hook's notice of a
# failed prediction at the first cell of every goal and writes no problem.
# A preamble "(* stub-orphan <name> *)" makes it write the problems of a goal
# without a hook, "(* stub-bug <name> <cell> *)" print the notice of a bug of
# the translation at that cell and stop the goal there, "(* stub-notprop
# <name> *)" print that the goal is not a proposition, and "(* stub-silent
# <name> *)" write no problem of the goal and say nothing.  Like rocq c, it
# writes a .vo beside the file it compiles.
STUB_ROCQ = r'''#!/usr/bin/env python3
import fcntl, hashlib, json, os, re, subprocess, sys, time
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
                          "path0": os.environ["PATH"].split(":")[0],
                          "rocq": os.path.abspath(sys.argv[0]), "cwd": os.getcwd(),
                          "source": os.path.realpath(args[-1]), "pid": os.getpid()}) + "\n")
with open(args[-1][:-2] + ".vo", "w") as vo:
    vo.write(" ".join(mode) + "\n")
ten = [f"{s}-{n}" for s in ("knn", "nbayes") for n in (32, 64, 128, 256, 1024)]
cells = ten if legacy or cells_variable is None else cells_variable.split()
names = re.findall(r'hammer_hook "[^"]*" "([^"]+)"\.', text)
if mode[0] == "reconstr":
    if re.search(os.environ.get("STUB_REPLAY_FAIL", "^$"), os.getcwd()):
        print("Error: the stub fails here")
        sys.exit(1)
    if re.search(os.environ.get("STUB_REPLAY_HANG", "^$"), os.getcwd()):
        time.sleep(1000)
    def matches(variable, text):
        return re.search(os.environ.get(variable, "^$"), text)
    def count(delta):
        with open(os.environ["STUB_REPLAY_PEAK"], "a+") as counter:
            fcntl.flock(counter, fcntl.LOCK_EX)
            counter.seek(0)
            running, peak = map(int, counter.read().split() or (0, 0))
            counter.seek(0)
            counter.truncate()
            counter.write(f"{running + delta} {max(peak, running + delta)}")
    if "STUB_REPLAY_PEAK" in os.environ:
        count(1)
        time.sleep(0.3)
        count(-1)
    if matches("STUB_REPLAY_SLOW", os.getcwd()):
        time.sleep(0.6)
        while time.process_time() < 0.3:
            pass
    replayed = ("Theorem",) if legacy else ("Theorem", "ContradictoryAxioms")
    for name in names:
        print(f"Processing theorem {name}...")
        if matches("STUB_REPLAY_SKIP", name):
            continue
        if matches("STUB_REPLAY_EXTRA", name):
            print(f"Reconstructing theorem {name} (vampire-nbayes-1024)...")
        for cell in reversed(cells):
            for prover in ("cvc4", "z3", "eprover", "vampire"):
                where = f"{prover}-{cell}"
                os.makedirs(os.path.join("out", where), exist_ok=True)
                result = os.path.join("out", where, name + ".out")
                try:
                    output = open(os.path.join("atp", "o", where, name + ".p")).read()
                except OSError:
                    continue
                status = re.search(r"^[#%]? *SZS status (\w+)", output, re.M)
                if status and status.group(1) in replayed and not os.path.exists(result):
                    print(f"Reconstructing theorem {name} ({where})...")
                    if matches("STUB_REPLAY_RAISE", f"{name} {where}"):
                        print("Hammer error: ATP premise stub_missing not found in the environment.")
                        continue
                    if matches("STUB_REPLAY_KILL", f"{name} {where}"):
                        continue
                    tactic = "stub-tactic"
                    if "STUB_TACTIC_DIGEST" in os.environ:
                        tactic += " " + hashlib.sha256(output.encode()).hexdigest()[:12]
                    named = "another_goal" if matches("STUB_REPLAY_WRONG", f"{name} {where}") else name
                    line = f"Failure {named} {where}" if prover == "cvc4" else f"Success {named} {where} {tactic}"
                    with open(result, "w") as out:
                        out.write(line + "\n")
                    print(line)
    sys.exit(0)
differ = set(re.findall(r"\(\* stub-differ (\S+) \*\)", text))
contra = set(re.findall(r"\(\* stub-contra (\S+) \*\)", text))
names += re.findall(r"\(\* stub-orphan (\S+) \*\)", text)
bug = dict(re.findall(r"\(\* stub-bug (\S+) (\S+) \*\)", text))
notprop = set(re.findall(r"\(\* stub-notprop (\S+) \*\)", text))
silent = set(re.findall(r"\(\* stub-silent (\S+) \*\)", text))
predicted = subprocess.run(["predict"]).returncode == 0
preamble = hashlib.sha256("".join(re.findall(r"\(\*.*?\*\)", text)).encode()).hexdigest()
def say(line):
    if not legacy:
        print(line)
for name in names:
    say(f"Processing theorem {name}...")
    if name in notprop:
        say("Goal not a proposition.")
        continue
    for cell in cells:
        say(f"Parameters: {cell}")
        if not predicted:
            say("Hammer error: Dependency prediction failed.")
            say("Prediction command: predict stub")
            break
        if bug.get(name) == cell:
            say("CoqHammer bug: please report: stub translation failure")
            break
        if name in silent:
            continue
        lines = ["fof('$_lam_1', axiom, ![V]:(happ(c_24__lam__1, V) = cf(V))).",
                 "fof(cell, axiom, p(c" + cell.replace("-", "_2d") + "))."]
        if name in differ:
            lines.append("fof(extra, axiom, p(cextra)).")
        if name in contra:
            lines.append("fof(contra, axiom, p(ccontra)).")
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
# a second status line, cstarted a status that is not terminal, cextra
# makes the answer Timeout and ccontra ContradictoryAxioms.  STUB_VARY adds a
# line that differs at each call.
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
if grep -q ccontra "$problem"; then status=ContradictoryAxioms; fi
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

# prepare-corpus.sh for a corpus of one file per goal of STUB_GOALS (default:
# the two goals of LIST), f1.v, f2.v, ..., one goal in each.
STUB_PREPARE = r'''#!/usr/bin/env python3
import os, sys
from pathlib import Path
problems = Path(sys.argv[sys.argv.index("--work-dir") + 1]) / "problems"
problems.mkdir()
goals = os.environ.get("STUB_GOALS", "dep_cast_compose dep_cast_refl").split()
for number, goal in enumerate(goals, 1):
    (problems / f"f{number}.v").write_text(
        f'Lemma {goal} : True.\nProof.\n  hammer_hook "test" "{goal}".\n  exact I.\nQed.\n')
'''

LIST = "# ./prepare-corpus.sh dependent-slice\n# names: two goals\ndep_cast_compose\ndep_cast_refl\n"
# The source file of the two goals in the committed dependent-slice sample.
SAMPLE = "sample/dependent_slice_smoke.v"
CELLS = "knn-32 knn-128"
ROUNDS = 2
PROVERS = ("eprover", "vampire", "z3", "cvc4")
BINARY = {"eprover": "eprover", "vampire": "vampire", "z3": "z3_tptp", "cvc4": "cvc4"}
# The switch-state of the opam switch whose bin holds the stub rocq: the
# rocq of the class's bin, whose prefix is the class's directory.
SWITCH_STATE = """opam-version: "2.0"
compiler: [
  "ocaml.5.3.0"
]
installed: [
  "coq-core.9.2.0"
  "dune.3.23.1"
  "ocaml.5.3.0"
  "rocq-bignums.9.0.0+rocq9.2"
  "rocq-core.9.2.0"
  "rocq-stdpp.1.13.0"
]
pinned: "rocq-equations.dev"
"""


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
        (cls.tmp / layout.SWITCH_STATE).parent.mkdir()
        (cls.tmp / layout.SWITCH_STATE).write_text(SWITCH_STATE)
        cls.coqlib = make_installation(cls.tmp / "install", "workspace plugin\n")
        cls.prefix = cls.tmp / "prefix"
        (cls.prefix / "coq").mkdir(parents=True)
        (cls.prefix / "bin").mkdir()
        write_executable(cls.prefix / "bin" / "rocq", STUB_ROCQ)
        (cls.prefix / "coq" / "legacy").touch()
        cls.list = cls.tmp / "list.txt"
        cls.list.write_text(LIST)
        cls.arms = cls.tmp / "arms.tsv"
        cls.arms.write_text(
            "a\t\t\t\n"
            "b\t(* stub-differ dep_cast_refl *)\t\t\n"
            f"ref\t(* stub-contra dep_cast_compose *)\t{cls.prefix}\tlegacy\n"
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
        write_executable(directory / "stub-prepare", STUB_PREPARE)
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
                     patch: dict | None = None, defaults: bool = True,
                     goal_list: Path | None = None) -> subprocess.Popen:
        """The runner on OUT, with the stubs of PATH (default: the class's)
        and the settings of the base run unless DEFAULTS is false; PATCH
        replaces constants of paired_eval; GOAL_LIST is the --list (default:
        the class's)."""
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
        args = ["--list", str(goal_list or cls.list), "--arms", str(arms or cls.arms), "--out", str(out),
                *settings, "--jobs", "4", *extra]
        if patch is None:
            argv = [str(RUNNER), *args]
        else:
            argv = [sys.executable, "-B", "-c", SEAM, str(TOOLS), json.dumps(patch), *args]
        return subprocess.Popen(argv, cwd=cls.tmp, env=environment, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def copy_base(self, name: str, jobs: int | None = None) -> Path:
        """A copy of the base run; with JOBS, as if it had been run with
        --jobs JOBS."""
        out = self.tmp / name
        shutil.copytree(self.base, out, symlinks=True)
        if jobs is not None:
            manifest = layout.read_manifest(out)
            manifest["settings"]["jobs"] = jobs
            layout.write_manifest(out, manifest)
        return out

    def calls(self, tag: str) -> list[list[str]]:
        path = self.tmp / f"provers-{tag}.log"
        return [line.split() for line in path.read_text().splitlines()] if path.exists() else []

    def rocq_calls(self, tag: str, mode: str | None = None) -> list[dict]:
        """The stub rocq's compilations under TAG, in MODE only if given."""
        path = self.tmp / f"rocq-{tag}.log"
        calls = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
        return [call for call in calls if mode is None or call["mode"][0] == mode]

    def replayed(self, tag: str) -> list[tuple]:
        """The (arm, round) of each compilation in reconstr mode under TAG,
        from its working directory DIR/<arm>/round<r>/replay-work, with the
        source file it compiled."""
        return sorted((Path(call["cwd"]).parts[-3], int(Path(call["cwd"]).parts[-2][len("round"):]),
                       Path(call["source"]).name) for call in self.rocq_calls(tag, "reconstr"))

    def replay_rows(self, out: Path) -> list[dict]:
        return layout.read_tsv(out / layout.REPLAYS, layout.REPLAYS_COLUMNS)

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

    def run_external(self, name: str, problems: dict[str, str], *extra: str, env: dict | None = None,
                     **options):
        """Arm a, on a corpus of one file per goal of PROBLEMS, and an
        external arm NAME with PROBLEMS, in one round of knn-32: the result,
        the output directory and the rows of NAME."""
        source = self.tmp / f"{name}-source"
        goal_list = self.tmp / f"{name}-list.txt"
        if not source.exists():
            self.external_source(source.name, problems, cells="knn-32")
            goal_list.write_text("# ./prepare-corpus.sh dependent-slice\n" + "".join(f"{goal}\n" for goal in problems))
        out = self.tmp / name
        result = self.run_runner(out, name, "--external-arm", f"{name}={source}", "--rounds", "1",
                                 "--cells", "knn-32", *extra, arms=self.arms_one, goal_list=goal_list,
                                 env={"STUB_GOALS": " ".join(problems), **(env or {})},
                                 patch={"PREPARE_CORPUS": str(self.bin / "stub-prepare")}, **options)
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
            expected = {("b", "dep_cast_refl"): "Timeout", ("ref", "dep_cast_compose"): "ContradictoryAxioms"}
            self.assertEqual(row["status"], expected.get((row["arm"], row["goal"]), "Theorem"), row)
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
        # Every problem has its .meta, and every row and every compilation
        # was written by the base run's only invocation.
        self.assertTrue(all(HEX.fullmatch(row["meta_sha256"]) for row in problems.values()))
        self.assertEqual({row["invocation"] for row in [*rows, *self.replay_rows(self.base)]}, {"0"})

    def test_rounds_rotate_the_order_of_the_arms(self):
        self.assertIn("round 1: order a b ref;", self.base_stdout)
        self.assertIn("round 2: order b ref a;", self.base_stdout)

    def test_generation_passes_the_cells_and_selects_the_plugin(self):
        calls = self.rocq_calls("base", "gen-atp")
        self.assertEqual(len(calls), 3)
        workspace = [call for call in calls if call["coqlib"] is None]
        self.assertEqual([call["cells"] for call in workspace], [CELLS, CELLS])
        self.assertTrue(all(call["mode"] == ["gen-atp"] for call in calls))
        (legacy,) = [call for call in calls if call["coqlib"] is not None]
        self.assertEqual(legacy["coqlib"], str(self.prefix / "coq"))
        self.assertIsNone(legacy["cells"])
        self.assertEqual(legacy["path0"], str(self.prefix / "bin"))
        self.assertEqual(legacy["rocq"], str(self.prefix / "bin" / "rocq"))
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
        self.assertFalse((out / layout.REPLAYS).exists())
        self.assertEqual(self.calls("intros"), [])
        # The rounds and the replays of a generated directory, by the
        # command without --only-generate.
        result = self.run_runner(out, "intros-rounds", "--mode", "intros", arms=self.arms_one)
        self.assert_complete(result, out)
        self.assertEqual([call["mode"] for call in self.rocq_calls("intros-rounds")],
                         [["reconstr", "intros"]] * ROUNDS)
        self.assertEqual(len(self.replay_rows(out)), ROUNDS)

    def test_workspace_arm_without_sidecars_fails_its_generation(self):
        out = self.tmp / "no-prov"
        result = self.run_runner(out, "no-prov", "--only-generate", arms=self.arms_one,
                                 env={"STUB_NO_PROV": "1"})
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("has no provenance sidecar", result.stderr)
        self.assertIsNone(layout.read_manifest(out)["arms"][0]["generation"])

    def test_a_failed_prediction_fails_the_generation(self):
        bin_dir = self.tmp / "bin-predict"
        self.make_bin(bin_dir)
        write_executable(bin_dir / "predict", "#!/bin/sh\nexit 1\n")
        out = self.tmp / "predict"
        result = self.run_runner(out, "predict", "--only-generate", arms=self.arms_one, path=bin_dir)
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("generation of arm a failed: 2 cells of goals have no problem for a reason that is not "
                      "the translation's: dep_cast_compose knn-32 infrastructure (Hammer error: Dependency "
                      "prediction failed.), dep_cast_refl knn-32 infrastructure", result.stderr)
        self.assertIsNone(layout.read_manifest(out)["arms"][0]["generation"])
        reasons = layout.read_generation(out, "a")
        self.assertEqual(reasons[("knn-128", "dep_cast_refl")]["reason"], layout.NOT_ATTEMPTED)
        # Once predict works, the next command generates the arm again.
        write_executable(bin_dir / "predict", "#!/bin/sh\n")
        result = self.run_runner(out, "predict-again", "--only-generate", arms=self.arms_one, path=bin_dir)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(len(self.rocq_calls("predict-again", "gen-atp")), 1)
        self.assertEqual({row["reason"] for row in layout.read_generation(out, "a").values()}, {layout.PROBLEM})
        self.assertIn(f"arm a: 0 goals with a translation error; see {layout.generation_tsv(out, 'a')}",
                      result.stdout)

    def test_the_generation_records_why_a_goal_has_no_problem(self):
        out = self.tmp / "reasons"
        arms = self.write_arms("arms-reasons.tsv", (
            "e\t(* stub-bug dep_cast_refl knn-128 *)\t\t\n"
            "n\t(* stub-notprop dep_cast_refl *)\t\t\n"
            f"old\t(* stub-notprop dep_cast_refl *)\t{self.prefix}\tlegacy\n"
            "s\t(* stub-silent dep_cast_refl *)\t\t\n"))
        cells = ("--cells", "knn-32 knn-128 knn-1024", "--only-generate")
        result = self.run_runner(out, "reasons", *cells, arms=arms)
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("generation of arm s failed: 3 cells of goals have no problem for a reason that is not "
                      "the translation's: dep_cast_refl knn-32 unexplained", result.stderr)
        self.assertIn(f"arm e: 1 goals with a translation error; see {layout.generation_tsv(out, 'e')}",
                      result.stdout)
        self.assertIn("arm n: 0 goals with a translation error", result.stdout)
        self.assertEqual([entry["generation"] is not None for entry in layout.read_manifest(out)["arms"]],
                         [True, True, True, False])
        notice = "CoqHammer bug: please report: stub translation failure"
        expected = {
            # A translation error at the second cell: the third is not
            # attempted.
            "e": {"knn-32": (layout.PROBLEM, layout.NONE), "knn-128": (layout.TRANSLATION_ERROR, notice),
                  "knn-1024": (layout.NOT_ATTEMPTED, notice)},
            "n": dict.fromkeys(("knn-32", "knn-128", "knn-1024"), (layout.NOT_A_PROPOSITION, layout.NONE)),
            # The stub's legacy log has no goal line: its plugin cannot say.
            "old": dict.fromkeys(("knn-32", "knn-128", "knn-1024"), (layout.UNKNOWN, layout.NONE)),
        }
        for arm, reasons in expected.items():
            rows = layout.read_generation(out, arm)
            self.assertEqual(len(rows), 2 * 3)
            for cell, reason in reasons.items():
                self.assertEqual((rows[(cell, "dep_cast_refl")]["reason"], rows[(cell, "dep_cast_refl")]["notice"]),
                                 reason, (arm, cell))
                self.assertEqual(rows[(cell, "dep_cast_compose")]["reason"], layout.PROBLEM)
        # A command without the failed arm drops it; the others are bound.
        arms = self.write_arms("arms-reasons-bound.tsv", "".join(arms.read_text().splitlines(True)[:3]))
        result = self.run_runner(out, "reasons-bound", *cells, arms=arms)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.rocq_calls("reasons-bound"), [])

    # -- reconstruction ------------------------------------------------------

    def test_each_arm_and_round_is_replayed_into_its_own_out(self):
        rows = self.replay_rows(self.base)
        self.assertEqual(sorted((row["arm"], int(row["round"])) for row in rows),
                         [(arm, r) for arm in ("a", "b", "ref") for r in range(1, ROUNDS + 1)])
        # a replays all 16 outputs; b's dep_cast_refl outputs report Timeout,
        # which is not replayed; ref's plugin leaves the ContradictoryAxioms
        # outputs of dep_cast_compose.
        counts = {"a": (16, 0), "b": (8, 0), "ref": (8, 8)}
        for row in rows:
            arm, round_number = row["arm"], int(row["round"])
            self.assertEqual((row["file"], row["status"]), (SAMPLE, layout.COMPILED), row)
            self.assertRegex(row["inputs_sha256"], HEX)
            self.assertRegex(row["outputs_sha256"], HEX)
            self.assertGreater(float(row["cpu_seconds"]), 0, row)
            self.assertGreaterEqual(float(row["wall_seconds"]), float(row["cpu_seconds"]) / 4, row)
            self.assertEqual((int(row["replays"]), int(row["unreplayed_contradictory"])), counts[arm], row)
            results = list((layout.round_dir(self.base, arm, round_number) / "out").glob("*/*.out"))
            self.assertEqual(len(results), counts[arm][0])
            log = layout.replay_log_path(self.base, arm, round_number, SAMPLE).read_text()
            self.assertTrue(log.startswith("== ") and "finished" in log.splitlines()[0], log)
            # The compilation's limit: the per-file limit of a generation and
            # 122 s for each of the file's 16 outputs.
            self.assertIn(f'--timeout "{5400 + 16 * 122}"', log)
            self.assertFalse(layout.replay_work_dir(self.base, arm, round_number).exists())
        for round_number in range(1, ROUNDS + 1):
            def result(arm, prover, goal):
                path = layout.result_path(self.base, arm, round_number, prover, "knn-32", goal)
                return path.read_text() if path.exists() else None
            self.assertEqual(result("a", "eprover", "dep_cast_compose"),
                             "Success dep_cast_compose eprover-knn-32 stub-tactic\n")
            self.assertEqual(result("b", "cvc4", "dep_cast_compose"), "Failure dep_cast_compose cvc4-knn-32\n")
            self.assertIsNone(result("b", "vampire", "dep_cast_refl"))
            self.assertIsNone(result("ref", "vampire", "dep_cast_compose"))
            self.assertEqual(result("ref", "vampire", "dep_cast_refl"),
                             "Success dep_cast_refl vampire-knn-32 stub-tactic\n")
        state = layout.completeness(self.base, layout.read_manifest(self.base))
        self.assertTrue(state.complete)
        self.assertEqual(state.replays_expected, 3 * ROUNDS)
        self.assertIn(f"cells of 3 arms in {ROUNDS} rounds, {3 * ROUNDS} replay compilations", self.base_stdout)

    def test_each_arm_is_replayed_in_its_own_configuration(self):
        calls = self.rocq_calls("base", "reconstr")
        self.assertEqual(len(calls), 3 * ROUNDS)
        for call in calls:
            arm, round_name = Path(call["cwd"]).parts[-3:-1]
            self.assertEqual(call["cwd"], str(layout.replay_work_dir(self.base, arm, int(round_name[5:]))))
            self.assertEqual(call["source"], str(layout.work_dir(self.base, arm) / "problems" / SAMPLE))
            self.assertEqual(call["mode"], ["reconstr"])
            if arm == "ref":
                self.assertEqual((call["coqlib"], call["cells"], call["rocq"]),
                                 (str(self.prefix / "coq"), None, str(self.prefix / "bin" / "rocq")))
            else:
                self.assertEqual((call["coqlib"], call["cells"], call["rocq"]), (None, CELLS, str(self.bin / "rocq")))
        # The compiled files of a replay are not written beside the sources.
        for arm in ("a", "b", "ref"):
            self.assertEqual((layout.work_dir(self.base, arm) / "problems" / SAMPLE).with_suffix(".vo").read_text(),
                             "gen-atp\n")

    def test_external_arms_are_replayed_with_the_sources_of_their_based_on_arm(self):
        problems = {"dep_cast_compose": "fof(a, axiom, p(ccontra)).\n", "dep_cast_refl": "fof(a, axiom, p(cb)).\n"}
        x = self.external_source("x-source", problems, cells="knn-32")
        y = self.external_source("y-source", problems, based_on="ref", cells="knn-32")
        out = self.tmp / "external-replays"
        arms = self.write_arms("arms-external.tsv", f"a\t\t\t\nref\t\t{self.prefix}\tlegacy\n")
        result = self.run_runner(out, "external-replays", "--external-arm", f"x={x}", "--external-arm", f"y={y}",
                                 "--rounds", "1", "--cells", "knn-32", arms=arms)
        self.assert_complete(result, out)
        rows = {row["arm"]: row for row in self.replay_rows(out)}
        # The workspace plugin replays the ContradictoryAxioms outputs, the
        # legacy one does not.
        self.assertEqual((rows["x"]["replays"], rows["x"]["unreplayed_contradictory"]), ("8", "0"))
        self.assertEqual((rows["y"]["replays"], rows["y"]["unreplayed_contradictory"]), ("4", "4"))
        calls = {Path(call["cwd"]).parts[-3]: call for call in self.rocq_calls("external-replays", "reconstr")}
        self.assertEqual(sorted(calls), ["a", "ref", "x", "y"])
        for arm, based_on in (("x", "a"), ("y", "ref")):
            self.assertEqual(calls[arm]["source"], str(layout.work_dir(out, based_on) / "problems" / SAMPLE))
            for column in ("coqlib", "cells", "rocq", "path0"):
                self.assertEqual(calls[arm][column], calls[based_on][column], (arm, column))
            self.assertFalse(layout.work_dir(out, arm).exists())
            self.assertEqual(layout.result_path(out, arm, 1, "z3", "knn-32", "dep_cast_refl").read_text(),
                             "Success dep_cast_refl z3-knn-32 stub-tactic\n")
        self.assertEqual(calls["y"]["coqlib"], str(self.prefix / "coq"))

    def test_a_rerun_cell_replays_its_file_again_in_every_arm_tied_to_it(self):
        out = self.tmp / "two-files"
        arms = self.write_arms("arms-two.tsv", "a\t\t\t\nd\t\t\t\n")
        options = ("--rounds", "1", "--cells", "knn-32", "--provers", "eprover vampire")
        patch = {"PREPARE_CORPUS": str(self.bin / "stub-prepare")}
        result = self.run_runner(out, "two-files", *options, arms=arms, patch=patch)
        self.assert_complete(result, out)
        self.assertEqual(self.replayed("two-files"), [(arm, 1, f"{f}.v") for arm in ("a", "d") for f in ("f1", "f2")])
        # The source of d's tie for dep_cast_compose (in f1.v) is run again,
        # with the same output: f1.v is replayed again in both arms.
        source = layout.last_runs(out)[("a", 1, "knn-32", "eprover", "dep_cast_compose")]
        layout.stored_output(out, source).unlink()
        result = self.run_runner(out, "two-files-rerun", *options, arms=arms, patch=patch)
        self.assert_complete(result, out)
        self.assertEqual(len(self.calls("two-files-rerun")), 1)
        self.assertEqual(self.replayed("two-files-rerun"), [("a", 1, "f1.v"), ("d", 1, "f1.v")])
        # An edited result, a lost one and a stray one of the file's goal in
        # a directory of no expected cell are each noticed, and the file is
        # replayed again; a stale result is not kept.
        edited = layout.result_path(out, "a", 1, "eprover", "knn-32", "dep_cast_refl")
        lost = layout.result_path(out, "a", 1, "vampire", "knn-32", "dep_cast_refl")
        stray = layout.result_path(out, "d", 1, "vampire", "nbayes-1024", "dep_cast_compose")
        for tag, change, replayed in (
            ("edited", lambda: edited.write_text("Failure stale\n"), ("a", 1, "f2.v")),
            ("lost", lost.unlink, ("a", 1, "f2.v")),
            ("stray", lambda: (stray.parent.mkdir(), stray.write_text("Failure stray\n")), ("d", 1, "f1.v")),
        ):
            change()
            result = self.run_runner(out, f"two-files-{tag}", *options, arms=arms, patch=patch)
            self.assert_complete(result, out)
            self.assertEqual(self.replayed(f"two-files-{tag}"), [replayed], tag)
            self.assertEqual(self.calls(f"two-files-{tag}"), [])
        self.assertEqual(edited.read_text(), "Success dep_cast_refl eprover-knn-32 stub-tactic\n")
        self.assertEqual(lost.read_text(), "Success dep_cast_refl vampire-knn-32 stub-tactic\n")
        self.assertFalse(stray.exists())

    def test_a_directory_of_the_rounds_alone_is_replayed(self):
        out = self.copy_base("unreplayed")
        (out / layout.REPLAYS).unlink()
        for path in [*out.glob("*/round*/out"), *out.glob("*/round*/logs/reconstr")]:
            shutil.rmtree(path)
        runs = (out / layout.RUNS).read_bytes()
        result = self.run_runner(out, "unreplayed")
        self.assert_complete(result, out)
        self.assertEqual((out / layout.RUNS).read_bytes(), runs)
        self.assertEqual(self.calls("unreplayed"), [])
        self.assertEqual(len(self.rocq_calls("unreplayed", "reconstr")), 3 * ROUNDS)
        results = sorted(path.relative_to(out) for path in out.glob("*/round*/out/*/*.out"))
        self.assertEqual(results, sorted(path.relative_to(self.base) for path in self.base.glob("*/round*/out/*/*.out")))

    def test_a_failed_compilation_is_not_a_result(self):
        out = self.copy_base("replay-failed")
        (out / layout.REPLAYS).unlink()
        result = self.run_runner(out, "replay-failed",
                                 env={"STUB_REPLAY_FAIL": "/replay-failed/(b/round1|ref/round2)/"})
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
        self.assertIn(f"0 of {3 * ROUNDS * 2 * 2 * 4} cells not finished, 0 infrastructure-missing; "
                      f"2 of {3 * ROUNDS} replay compilations not finished, 2 infrastructure-missing "
                      f"(b round 1 {SAMPLE}, ref round 2 {SAMPLE}; "
                      "their logs are in <arm>/round<r>/logs/reconstr/)", result.stdout)
        failed = {(row["arm"], row["round"]): row for row in self.replay_rows(out)
                  if row["status"] == layout.INFRASTRUCTURE_MISSING}
        self.assertEqual(sorted(failed), [("b", "1"), ("ref", "2")])
        for row in failed.values():
            self.assertEqual({row[c] for c in ("outputs_sha256", "cpu_seconds", "replays")}, {layout.NONE})
        for arm, round_number in (("b", 1), ("ref", 2)):
            log = layout.replay_log_path(out, arm, round_number, SAMPLE).read_text()
            attempt = log[log.rindex("\n== ") + 1:]
            self.assertIn(layout.INFRASTRUCTURE_MISSING, attempt.splitlines()[0])
            self.assertIn("make status 2", attempt)
            self.assertIn("Error: the stub fails here", attempt)
        result = self.run_runner(out, "replay-retried")
        self.assert_complete(result, out)
        self.assertEqual(self.replayed("replay-retried"), [("b", 1, Path(SAMPLE).name), ("ref", 2, Path(SAMPLE).name)])
        self.assertEqual(layout.replay_log_path(out, "b", 1, SAMPLE).read_text().count("== "), 3)

    def test_an_interrupted_replay_stage_resumes_with_the_missing_compilations(self):
        out = self.copy_base("replay-interrupted", jobs=12)
        (out / layout.REPLAYS).unlink()
        # --jobs 12: the three compilations of round 1 at once.
        process = self.start_runner(out, "replay-interrupted", "--jobs", "12",
                                    env={"STUB_REPLAY_HANG": "/replay-interrupted/b/round1/"})
        deadline = time.monotonic() + 60
        hung = None
        while time.monotonic() < deadline:
            time.sleep(0.05)
            hung = next((call for call in self.rocq_calls("replay-interrupted", "reconstr")
                         if "/b/round1/" in call["cwd"]), None)
            if hung is not None and len((out / layout.REPLAYS).read_text().splitlines()) == 3:
                break
        self.assertIsNotNone(hung)
        process.send_signal(signal.SIGTERM)
        stdout, stderr = process.communicate(timeout=30)
        self.assert_incomplete(subprocess.CompletedProcess(process.args, process.returncode, stdout, stderr),
                               "interrupted; the same command resumes it")
        with self.assertRaises(ProcessLookupError):
            os.kill(hung["pid"], 0)
        self.assertEqual(list(out.glob("*/round*/replay-work")), [])
        self.assertEqual(sorted((row["arm"], row["round"]) for row in self.replay_rows(out)),
                         [("a", "1"), ("ref", "1")])
        result = self.run_runner(out, "replay-resumed", "--jobs", "12")
        self.assert_complete(result, out)
        name = Path(SAMPLE).name
        self.assertEqual(self.replayed("replay-resumed"), [("a", 2, name), ("b", 1, name), ("b", 2, name),
                                                           ("ref", 2, name)])

    def test_replays_run_file_major_and_read_their_rounds_outputs(self):
        out = self.tmp / "file-major"
        arms = self.write_arms("arms-file-major.tsv", "a\t\t\t\nd\t\t\t\n")
        result = self.run_runner(out, "file-major", "--cells", "knn-32", "--provers", "eprover vampire",
                                 arms=arms, env={"STUB_VARY": "1", "STUB_TACTIC_DIGEST": "1"},
                                 patch={"PREPARE_CORPUS": str(self.bin / "stub-prepare")})
        self.assert_complete(result, out)
        # --jobs 4: one compilation at a time, in the order they are queued:
        # by file, the arms of a file in the order of the round.
        self.assertEqual(
            [(Path(call["cwd"]).parts[-2], Path(call["source"]).name, Path(call["cwd"]).parts[-3])
             for call in self.rocq_calls("file-major", "reconstr")],
            [("round1", "f1.v", "a"), ("round1", "f1.v", "d"), ("round1", "f2.v", "a"), ("round1", "f2.v", "d"),
             ("round2", "f1.v", "d"), ("round2", "f1.v", "a"), ("round2", "f2.v", "d"), ("round2", "f2.v", "a")])
        self.assertIn("round 1: 4 replay compilations, 1 at a time", result.stdout)
        # Each file replays the two outputs of its own goal.
        self.assertEqual(sorted((row["arm"], row["round"], row["file"], row["replays"])
                                for row in self.replay_rows(out)),
                         [(arm, r, f"{f}.v", "2") for arm in ("a", "d") for r in ("1", "2") for f in ("f1", "f2")])
        # STUB_VARY makes each output differ by round: each round's results
        # carry the digest of that round's outputs.
        for row in layout.last_runs(out).values():
            output = layout.stored_output(out, row).read_bytes()
            result_text = layout.result_path(out, row["arm"], int(row["round"]), row["prover"], row["cell"],
                                             row["goal"]).read_text()
            self.assertTrue(result_text.endswith(f" stub-tactic {hashlib.sha256(output).hexdigest()[:12]}\n"),
                            (row, result_text))
        self.assertNotEqual(layout.stored_output(out, layout.last_runs(out)[("a", 1, "knn-32", "eprover", "dep_cast_refl")]).read_bytes(),
                            layout.stored_output(out, layout.last_runs(out)[("a", 2, "knn-32", "eprover", "dep_cast_refl")]).read_bytes())

    def test_replay_concurrency_and_times(self):
        out = self.copy_base("replay-load", jobs=8)
        (out / layout.REPLAYS).unlink()
        peak = self.tmp / "replay-peak"
        result = self.run_runner(out, "replay-load", "--jobs", "8",
                                 env={"STUB_REPLAY_PEAK": str(peak), "STUB_REPLAY_SLOW": "/replay-load/a/round1/"})
        self.assert_complete(result, out)
        # --jobs 8 loads 8 cores, REPLAY_CORES (4) per compilation: two of
        # the three compilations of a round at a time.
        self.assertEqual(peak.read_text(), "0 2")
        self.assertIn("round 1: 3 replay compilations, 2 at a time", result.stdout)
        row = next(row for row in self.replay_rows(out) if (row["arm"], row["round"]) == ("a", "1"))
        # The stub sleeps 0.3 s and 0.6 s and burns 0.3 s of CPU time.
        self.assertGreaterEqual(float(row["wall_seconds"]), 1.1, row)
        self.assertGreaterEqual(float(row["cpu_seconds"]), 0.3, row)
        self.assertLess(float(row["cpu_seconds"]), 0.75, row)

    def test_a_replay_that_raises_is_a_result_without_reconstruction(self):
        out = self.copy_base("replay-raises")
        (out / layout.REPLAYS).unlink()
        result = self.run_runner(out, "replay-raises", env={"STUB_REPLAY_RAISE": "^dep_cast_refl vampire-knn-32$"})
        self.assert_complete(result, out)
        # b's dep_cast_refl outputs report Timeout and are not replayed.
        counts = {"a": ("16", "1"), "b": ("8", "0"), "ref": ("8", "1")}
        for row in self.replay_rows(out):
            self.assertEqual((row["status"], row["replays"], row["no_result"]),
                             (layout.COMPILED, *counts[row["arm"]]), row)
            self.assertFalse(layout.result_path(out, row["arm"], int(row["round"]), "vampire", "knn-32",
                                                "dep_cast_refl").exists())
        result = self.run_runner(out, "replay-raises-again")
        self.assert_complete(result, out)
        self.assertEqual(self.rocq_calls("replay-raises-again"), [])

    def test_a_replay_not_accounted_for_leaves_its_file_unfinished(self):
        out = self.copy_base("replay-unaccounted")
        name = Path(SAMPLE).name
        for env, unfinished, message in (
            # A killed replay: an attempt line, no result, no notice.
            ({"STUB_REPLAY_KILL": "^dep_cast_refl vampire-knn-32$"}, ("a", "ref"),
             "replay vampire-knn-32/dep_cast_refl: attempted, with neither a result nor the hook's error notice"),
            # Skipped replays: ref's plugin replays none of the outputs of
            # dep_cast_compose, which report ContradictoryAxioms there.
            ({"STUB_REPLAY_SKIP": "^dep_cast_compose$"}, ("a", "b"),
             "replay cvc4-knn-128/dep_cast_compose: not attempted, though its status is one the plugin replays"),
            ({"STUB_REPLAY_EXTRA": "^dep_cast_refl$"}, ("a", "b", "ref"),
             "replay vampire-nbayes-1024/dep_cast_refl: attempted, but not an output of the file"),
        ):
            (out / layout.REPLAYS).unlink()
            tag = f"replay-unaccounted-{next(iter(env))}"
            result = self.run_runner(out, tag, env=env)
            self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
            self.assertIn(f"{2 * len(unfinished)} of {3 * ROUNDS} replay compilations not finished, "
                          f"{2 * len(unfinished)} infrastructure-missing", result.stdout)
            rows = {(row["arm"], int(row["round"])): row for row in self.replay_rows(out)}
            for arm in ("a", "b", "ref"):
                for round_number in range(1, ROUNDS + 1):
                    status = rows[(arm, round_number)]["status"]
                    self.assertEqual(status, layout.INFRASTRUCTURE_MISSING if arm in unfinished else layout.COMPILED)
                    log = layout.replay_log_path(out, arm, round_number, SAMPLE).read_text()
                    attempt = log[log.rindex("== "):]
                    self.assertEqual(message in attempt, arm in unfinished, (env, arm, attempt))
            result = self.run_runner(out, f"{tag}-again")
            self.assert_complete(result, out)
            self.assertEqual(self.replayed(f"{tag}-again"),
                             sorted((arm, r, name) for arm in unfinished for r in range(1, ROUNDS + 1)))

    def test_the_sources_table_binds_the_hooked_files(self):
        manifest = layout.read_manifest(self.base)
        for arm in ("a", "b", "ref"):
            work = layout.work_dir(self.base, arm)
            self.assertEqual(layout.read_sources(self.base, arm), [{
                "file": SAMPLE, "sha256": layout.sha256_file(work / "problems" / SAMPLE),
                "goals": "dep_cast_refl dep_cast_compose",
            }])
            self.assertEqual(layout.read_sources(self.base, arm), layout.source_rows(work))
        # The compilations of a run are those of its sources.tsv, whatever
        # the working copy holds now.
        out = self.copy_base("sources-table")
        (layout.work_dir(out, "a") / "problems" / SAMPLE).unlink()
        (layout.work_dir(out, "b") / "problems" / "added.v").write_text(
            'Lemma added : True.\nProof.\n  hammer_hook "test" "added".\nQed.\n')
        self.assertEqual([(replay.key, replay.goals) for replay in layout.expected_replays(out, manifest)],
                         [((arm, r, SAMPLE), ("dep_cast_refl", "dep_cast_compose"))
                          for arm in ("a", "b", "ref") for r in range(1, ROUNDS + 1)])

    def test_a_goal_without_a_hook_is_refused_at_generation(self):
        out = self.tmp / "orphan"
        arms = self.write_arms("arms-orphan.tsv", "o\t(* stub-orphan dep_orphan *)\t\t\n")
        result = self.run_runner(out, "orphan", "--only-generate", arms=arms)
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("arm o: 1 goals of its problems have no hook in the sources of arm o, so no "
                      "compilation would replay their outputs: dep_orphan", result.stderr)
        source = self.external_source("unhooked-source", {"dep_cast_refl": "fof(a, axiom, p(cb)).\n",
                                                          "unhooked": "fof(a, axiom, p(cb)).\n"})
        out = self.copy_base("unhooked")
        result = self.run_runner(out, "unhooked", "--external-arm", f"x={source}")
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("arm x: 1 goals of its problems have no hook in the sources of arm a, so no "
                      "compilation would replay their outputs: unhooked", result.stderr)
        self.assertEqual(self.calls("unhooked"), [])

    def test_a_replay_with_another_plugin_is_refused(self):
        out = self.copy_base("replay-plugin")
        (out / layout.REPLAYS).unlink()
        coqlib = make_installation(self.tmp / "install-other", "another build\n")
        result = self.run_runner(out, "replay-plugin", env={"STUB_COQLIB": str(coqlib)})
        self.assert_incomplete(result, "stopped by the error above")
        self.assertIn("arm a: the plugin that would replay it", result.stderr)
        self.assertEqual(self.rocq_calls("replay-plugin", "reconstr"), [])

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
        source = self.external_source("hand-made", {"dep_cast_refl": self.HAND_MADE})
        out = self.copy_base("external")
        result = self.run_runner(out, "external", "--external-arm", f"x={source}")
        self.assert_complete(result, out)
        rows = layout.read_problems(out, "x")
        self.assertEqual(len(rows), 2)
        for row in rows:
            self.assertEqual(row["goal"], "dep_cast_refl")
            self.assertEqual(row["sha256"], layout.sha256_file(source / row["cell"] / "dep_cast_refl.p"))
            self.assertEqual(row["prov_sha256"], layout.ABSENT)
            self.assertEqual(int(row["bytes"]), len(self.HAND_MADE.encode()))
            self.assertEqual((row["formulas"], row["lifted_symbols"], row["symbols_by_arity"]),
                             ("5", "3", "0:5 1:2 2:4"))
        self.assertEqual((out / "x" / layout.BASED_ON).read_text(), "a\n")
        self.assertEqual({key: row["reason"] for key, row in layout.read_generation(out, "x").items()},
                         {(cell, goal): layout.PROBLEM if goal == "dep_cast_refl" else layout.ABSENT
                          for cell in CELLS.split() for goal in ("dep_cast_compose", "dep_cast_refl")})
        self.assertEqual(len(self.calls("external")), ROUNDS * 2 * 4)
        self.assertEqual(self.rows(out)[:len(self.rows(self.base))], self.rows(self.base))
        # A changed source is a changed definition; a source that is gone
        # was needed only for the copy.
        (source / "knn-32" / "dep_cast_refl.p").write_text(self.HAND_MADE + "fof(more, axiom, p(cmore)).\n")
        result = self.run_runner(out, "external", "--external-arm", f"x={source}")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"external arm x: the problems of {source} changed", result.stderr)
        shutil.rmtree(source)
        result = self.run_runner(out, "external-gone", "--external-arm", f"x={source}")
        self.assert_complete(result, out)
        self.assertEqual(self.calls("external-gone"), [])
        # More rounds name the external arm too.
        result = self.run_runner(out, "external-rounds", "--rounds", "3")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("does not name its arms x;", result.stderr)

    def test_problems_are_verified_when_a_directory_is_opened(self):
        out = self.copy_base("verified")
        result = self.run_runner(out, "verified")
        self.assert_complete(result, out)
        self.assertIn("verified the problems and sources of 3 arms in", result.stdout)
        problem = layout.problems_dir(out, "b", "knn-32") / "dep_cast_refl.p"
        problem.write_text(problem.read_text() + "fof(more, axiom, p(cmore)).\n")
        (layout.problems_dir(out, "a", "knn-128") / "dep_cast_compose.prov").unlink()
        (layout.problems_dir(out, "ref", "knn-128") / "dep_cast_compose.prov").write_text("new\n")
        # A hooked source edited, and one deleted.
        edited = layout.work_dir(out, "b") / "problems" / SAMPLE
        edited.write_text(edited.read_text() + "\n")
        deleted = layout.work_dir(out, "ref") / "problems" / SAMPLE
        deleted.unlink()
        result = self.run_runner(out, "verified")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("5 problem or source files", result.stderr)
        for path in (problem, layout.problems_dir(out, "a", "knn-128") / "dep_cast_compose.prov",
                     layout.problems_dir(out, "ref", "knn-128") / "dep_cast_compose.prov", edited, deleted):
            self.assertIn(str(path), result.stderr)
        self.assertEqual(self.calls("verified"), [])
        self.assertEqual(self.rocq_calls("verified"), [])
        # The selection metadata of a problem is bound too.
        out = self.copy_base("meta-verified")
        meta = layout.problems_dir(out, "a", "knn-32") / "dep_cast_refl.meta"
        meta.write_text("d_size=2\n")
        result = self.run_runner(out, "meta-verified")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"1 problem or source files of {out} are missing or differ from their problems.tsv, "
                      f"generation.tsv or sources.tsv, so its results do not stand for them: {meta}",
                      result.stderr)

    def test_rows_are_verified_against_problems_tsv_when_a_directory_is_opened(self):
        out = self.copy_base("rows-verified")
        # A problem and its row in problems.tsv changed together: the files
        # agree with the table, the rows of runs.tsv run on the old problem
        # do not.
        problem = layout.problems_dir(out, "b", "knn-32") / "dep_cast_refl.p"
        problem.write_text(problem.read_text() + "fof(more, axiom, p(cmore)).\n")
        rows = [layout.problem_row(row["cell"], problem)
                if (row["cell"], row["goal"]) == ("knn-32", "dep_cast_refl") else row
                for row in layout.read_problems(out, "b")]
        layout.write_tsv(layout.problems_tsv(out, "b"), layout.PROBLEMS_COLUMNS, rows)
        result = self.run_runner(out, "rows-verified")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("have a last row in runs.tsv whose problem_sha256 is not the sha256 of their problem",
                      result.stderr)
        self.assertIn("b round 1 knn-32 eprover dep_cast_refl", result.stderr)
        self.assertEqual(self.calls("rows-verified"), [])
        # generation.tsv agrees with problems.tsv.
        out = self.copy_base("reasons-verified")
        table = layout.generation_tsv(out, "a")
        rows = layout.read_tsv(table, layout.GENERATION_COLUMNS)
        rows[0]["reason"] = layout.TRANSLATION_ERROR
        layout.write_tsv(table, layout.GENERATION_COLUMNS, rows)
        self.assertIn(f"{table}: {rows[0]['cell']} {rows[0]['goal']}: error",
                      layout.inconsistency(out, layout.read_manifest(out), layout.read_tables(out)))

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
        self.assertEqual(self.rocq_calls("resume-again"), [])
        self.assertEqual(self.rows(out), self.rows(self.base))
        self.assertEqual(self.replay_rows(out), self.replay_rows(self.base))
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
        # The replays of the rounds of the two cells, and no other.
        self.assertEqual(self.replayed("repaired"), sorted({(row["arm"], int(row["round"]), Path(SAMPLE).name)
                                                            for row in (lost, unrecorded)}))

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
        self.assertEqual(len(self.rocq_calls("added", "gen-atp")), 1)
        self.assertEqual(self.replayed("added"), [("c", r, Path(SAMPLE).name) for r in range(1, ROUNDS + 1)])
        self.assertEqual(self.replay_rows(out)[:len(self.replay_rows(self.base))], self.replay_rows(self.base))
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
        self.assertIn(f"{3 * 3 * 2 * 2 * 4} cells of 3 arms in 3 rounds, 9 replay compilations", result.stdout)
        self.assertEqual(self.replayed("extended"), [(arm, 3, Path(SAMPLE).name) for arm in ("a", "b", "ref")])

    def test_more_rounds_for_some_arms_are_refused(self):
        out = self.copy_base("block")
        manifest = (out / layout.MANIFEST).read_bytes()
        arms = self.write_arms("arms-block.tsv", "a\t\t\t\nb\t(* stub-differ dep_cast_refl *)\t\t\n")
        result = self.run_runner(out, "block", "--rounds", "3", arms=arms)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"{out} has 2 rounds of every arm, and --rounds 3 extends every arm, but this command "
                      "does not name its arms ref; name every arm of the directory, or run a further block "
                      "for some arms in a new output directory with those arms", result.stderr)
        self.assertEqual((out / layout.MANIFEST).read_bytes(), manifest)
        self.assertEqual((self.calls("block"), self.rocq_calls("block")), ([], []))
        # The rounds it has, for some arms only.
        result = self.run_runner(out, "block-same", arms=arms)
        self.assert_complete(result, out)
        self.assertEqual((self.calls("block-same"), self.rocq_calls("block-same")), ([], []))

    def test_a_changed_harness_or_jobs_is_refused(self):
        manifest = layout.read_manifest(self.base)
        self.assertEqual(sorted(manifest["harness"]), sorted(layout.HARNESS_FILES))
        self.assertTrue(all(HEX.fullmatch(digest) for digest in manifest["harness"].values()))
        self.assertEqual(manifest["settings"]["harness_sha256"], layout.harness_digest(manifest["harness"]))
        self.assertEqual(manifest["settings"]["jobs"], 4)
        out = self.copy_base("harness")
        manifest["harness"]["atp/Makefile"] = "0" * 64
        manifest["settings"]["harness_sha256"] = layout.harness_digest(manifest["harness"])
        layout.write_manifest(out, manifest)
        recorded = (out / layout.MANIFEST).read_bytes()
        result = self.run_runner(out, "harness")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"{out} was made by another harness: atp/Makefile of eval/ differ from the files its "
                      "rows were made with", result.stderr)
        out = self.copy_base("jobs")
        result = self.run_runner(out, "jobs", "--jobs", "2")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"{out} was run with --jobs 4, this command gives 2: the measured times of a directory "
                      "are comparable only under one load", result.stderr)
        self.assertEqual((self.tmp / "harness" / layout.MANIFEST).read_bytes(), recorded)
        self.assertEqual(self.calls("harness") + self.calls("jobs"), [])

    def test_a_directory_of_another_layout_is_refused_in_one_line(self):
        for name in ("harness", "packages"):
            out = self.copy_base(f"other-layout-{name}")
            manifest = layout.read_manifest(out)
            del manifest[name]
            layout.write_manifest(out, manifest)
            result = self.run_runner(out, "other-layout")
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertEqual(result.stderr, f"run-paired-eval.sh: {out / layout.MANIFEST}: no {name}: not a "
                             "manifest the paired runner wrote\n")

    def test_the_installed_packages_and_the_digest_of_the_libraries(self):
        manifest = layout.read_manifest(self.base)
        self.assertEqual(manifest["packages"], {
            "coq-core": "9.2.0", "dune": "3.23.1", "ocaml": "5.3.0", "rocq-bignums": "9.0.0+rocq9.2",
            "rocq-core": "9.2.0", "rocq-stdpp": "1.13.0"})
        self.assertEqual(manifest["settings"]["libraries_sha256"], hashlib.sha256(
            b"coq-core.9.2.0\nrocq-bignums.9.0.0+rocq9.2\nrocq-core.9.2.0\nrocq-stdpp.1.13.0\n").hexdigest())
        self.assertEqual(layout.switch_prefix(str(self.bin / "rocq")), self.tmp)
        self.assertIsNone(layout.switch_prefix(None))
        prefix = self.tmp / "switch-forms"
        state = prefix / layout.SWITCH_STATE
        state.parent.mkdir(parents=True)
        for text, packages in (
            ('installed: ["rocq-core.9.2.0" "ocaml.5.3.0"]\n', {"rocq-core": "9.2.0", "ocaml": "5.3.0"}),
            ('roots: ["x.1"]\ninstalled: "rocq-core.9.2.0"\n', {"rocq-core": "9.2.0"}),
            ('roots: ["rocq-core.9.2.0"]\n', None),
            ('installed: ["rocq-core"]\n', None),
        ):
            state.write_text(text)
            self.assertEqual(layout.installed_packages(prefix), packages, text)
        state.write_bytes(b"installed: [\"\xff.1\"]\n")
        self.assertIsNone(layout.installed_packages(prefix))
        self.assertIsNone(layout.installed_packages(self.tmp / "nowhere"))
        self.assertIsNone(layout.installed_packages(None))
        self.assertIsNone(layout.libraries_digest(None))
        self.assertEqual(layout.libraries_digest({"ocaml": "5.3.0"}), hashlib.sha256(b"").hexdigest())

    def test_other_installed_libraries_are_refused(self):
        prefix = self.tmp / "other-switch"
        (prefix / "bin").mkdir(parents=True)
        for path in self.bin.iterdir():
            (prefix / "bin" / path.name).symlink_to(path)
        (prefix / layout.SWITCH_STATE).parent.mkdir()
        (prefix / layout.SWITCH_STATE).write_text(
            SWITCH_STATE.replace('  "coq-core.9.2.0"\n', "").replace("rocq-stdpp.1.13.0", "rocq-stdpp.1.14.0")
            .replace('  "rocq-core', '  "rocq-color.1.8.6"\n  "rocq-core').replace("dune.3.23.1", "dune.3.24.0"))
        out = self.copy_base("libraries")
        before = sorted((str(path), path.stat().st_mtime_ns) for path in out.rglob("*"))
        recorded = (out / layout.MANIFEST).read_bytes()
        result = self.run_runner(out, "libraries", path=prefix / "bin")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertEqual(result.stderr, f"run-paired-eval.sh: {out} was made against other installed libraries: "
                         "removed coq-core 9.2.0, added rocq-color 1.8.6, rocq-stdpp 1.13.0 -> 1.14.0; "
                         "use another --out\n")
        (prefix / layout.SWITCH_STATE).unlink()
        result = self.run_runner(out, "libraries", path=prefix / "bin")
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn(f"{out} was made against other installed libraries: this command reads no installed "
                      "packages (no .opam-switch/switch-state beside the bin of rocq), removed coq-core 9.2.0, "
                      "removed rocq-bignums", result.stderr)
        self.assertEqual((out / layout.MANIFEST).read_bytes(), recorded)
        self.assertEqual(sorted((str(path), path.stat().st_mtime_ns) for path in out.rglob("*")), before)
        self.assertEqual((self.calls("libraries"), self.rocq_calls("libraries")), ([], []))

    def test_rows_record_the_invocation_that_wrote_them(self):
        out = self.copy_base("invocations")
        arms = self.write_arms("arms-invocations.tsv", self.arms.read_text()
                               + "c\t(* stub-differ dep_cast_compose *)\t\t\n")
        result = self.run_runner(out, "invocations", arms=arms)
        self.assert_complete(result, out)
        invocations = layout.read_manifest(out)["invocations"]
        self.assertEqual(len(invocations), 2)
        self.assertTrue(all(isinstance(entry["worktree_modified"], bool) for entry in invocations))
        last = layout.last_runs(out)
        for key, row in last.items():
            self.assertEqual(layout.invocation_of(row), 1 if key[0] == "c" else 0, row)
            # c's tied cells copy a's runs of the first invocation.
            self.assertEqual(layout.run_invocation(row, last), int(key[0] == "c" and row["kind"] == "run"), row)
            if key[0] == "c":
                other = last[("a", *key[1:])]
                self.assertEqual(layout.same_invocation(row, other, last), row["kind"] == "tied", row)
        self.assertEqual({(row["arm"] == "c", row["invocation"]) for row in self.replay_rows(out)},
                         {(False, "0"), (True, "1")})

    def test_a_result_of_another_goal_is_not_a_result(self):
        out = self.copy_base("wrong-result")
        (out / layout.REPLAYS).unlink()
        result = self.run_runner(out, "wrong-result", env={"STUB_REPLAY_WRONG": "^dep_cast_refl vampire-knn-32$"})
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
        rows = {(row["arm"], int(row["round"])): row["status"] for row in self.replay_rows(out)}
        # b's dep_cast_refl outputs report Timeout and are not replayed.
        self.assertEqual(rows, {(arm, r): layout.COMPILED if arm == "b" else layout.INFRASTRUCTURE_MISSING
                                for arm in ("a", "b", "ref") for r in range(1, ROUNDS + 1)})
        wrong = layout.result_path(out, "a", 1, "vampire", "knn-32", "dep_cast_refl")
        self.assertIn(f"-- result {wrong}: not a result of the goal and the output of its path",
                      layout.replay_log_path(out, "a", 1, SAMPLE).read_text())
        result = self.run_runner(out, "wrong-result-again")
        self.assert_complete(result, out)
        # A compiled row that records such a result is an inconsistency for
        # the runner and for a reader.
        wrong.write_text("Success another_goal vampire-knn-32 stub-tactic\n")
        manifest = layout.read_manifest(out)
        replay = next(replay for replay in layout.expected_replays(out, manifest) if replay.key == ("a", 1, SAMPLE))
        rows = [dict(row, outputs_sha256=layout.replay_outputs_digest(out, replay))
                if layout.replay_key(row) == replay.key else row for row in self.replay_rows(out)]
        layout.write_tsv(out / layout.REPLAYS, layout.REPLAYS_COLUMNS, rows)
        self.assertIn(f"1 results of {out} do not name the goal and the output of their path: {wrong}",
                      layout.inconsistency(out, manifest, layout.read_tables(out)))
        result = self.run_runner(out, "wrong-result-refused")
        self.assertEqual(result.returncode, 2, result.stdout)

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
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
        self.assertIn("8 of 32 cells not finished, 8 infrastructure-missing (a round 1 knn-32 vampire "
                      "dep_cast_compose, ", result.stdout)
        rows = self.rows(out)
        self.assertEqual({row["status"] for row in rows if row["prover"] == "vampire"},
                         {layout.INFRASTRUCTURE_MISSING})
        self.assertNotIn("vampire", {call[0] for call in self.calls("missing")})
        self.assertIsNone(layout.read_manifest(out)["settings"]["binaries"]["vampire"])
        # A round is replayed only once all its cells are finished.
        self.assertIn("; 2 of 2 replay compilations not finished, 0 infrastructure-missing;", result.stdout)
        self.assertEqual(self.rocq_calls("missing", "reconstr"), [])
        result = self.run_runner(out, "missing-rerun", arms=self.arms_one)
        self.assert_complete(result, out)
        self.assertEqual(len(self.rocq_calls("missing-rerun", "reconstr")), ROUNDS)
        self.assertEqual({call[0] for call in self.calls("missing-rerun")}, {"vampire"})
        self.assertEqual(len(self.calls("missing-rerun")), ROUNDS * 2 * 2)
        self.assertEqual(layout.read_manifest(out)["settings"]["binaries"]["vampire"]["path"],
                         str(self.bin / "stub-prover"))

    def test_a_broken_prover_run_is_infrastructure_missing(self):
        problems = {
            "on_crash": "fof(a, axiom, p(ccrash)).\n",
            "on_two": "fof(a, axiom, p(ctwo)).\n",
            "on_started": "fof(a, axiom, p(cstarted)).\n",
        }
        result, out, rows = self.run_external("broken", problems)
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
        self.assertIn("12 of 24 cells not finished, 12 infrastructure-missing (broken round 1 knn-32 "
                      "eprover on_crash, ", result.stdout)
        self.assertEqual(len(rows), 3 * 4)
        for row in rows:
            self.assertEqual(row["status"], layout.INFRASTRUCTURE_MISSING, row)
            self.assertFalse(layout.stored_output(out, row).exists())
            log = layout.run_log_path(out, "broken", 1, row["prover"], "knn-32", row["goal"]).read_text()
            self.assertTrue(log.startswith("== "), log)
            self.assertIn(layout.INFRASTRUCTURE_MISSING, log.splitlines()[0])
            if row["goal"] == "on_crash":
                self.assertIn("Segmentation fault", log)
            else:
                self.assertIn("-- the output of the run:", log)
        # A prover that breaks on a problem every time keeps the run
        # incomplete, and its logs keep every attempt.
        result, out, rows = self.run_external("broken", problems)
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
        log = layout.run_log_path(out, "broken", 1, "vampire", "knn-32", "on_crash").read_text()
        self.assertEqual(log.count("Segmentation fault"), 2)

    def test_a_lingering_process_is_killed_and_the_run_finishes(self):
        sleepers = self.tmp / "sleepers"
        start = time.monotonic()
        result, out, rows = self.run_external("linger", {"on_linger": "fof(a, axiom, p(clinger)).\n"},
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
            log = layout.run_log_path(out, "linger", 1, row["prover"], "knn-32", "on_linger").read_text()
            self.assertIn("-- measure-cpu.py: 1 processes were still running", log)

    def test_a_hung_run_is_stopped_by_the_backstop(self):
        out = self.tmp / "hung"
        result = self.run_runner(out, "hung", "--rounds", "1", "--cells", "knn-32", "--provers",
                                 "eprover vampire", arms=self.arms_one,
                                 env={"STUB_HANG_GOAL": "dep_cast_refl"},
                                 patch={"BACKSTOP_MIN_SECONDS": 0, "BACKSTOP_FACTOR": 2})
        self.assert_incomplete(result, "the same command runs the unfinished cells and compilations again")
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
            "on_burn": "fof(a, axiom, p(cburn)).\n",
            "on_spin": "fof(a, axiom, p(cspin)).\n",
        }, env={"STUB_HTIMEOUT_SCALE": str(1 / 6)})
        self.assert_complete(result, out)
        self.assertEqual(len(rows), 2 * 4)
        for row in rows:
            cpu = float(row["cpu_seconds"])
            if row["goal"] == "on_burn":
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


class PhysicalCoresTest(unittest.TestCase):
    def test_the_threads_of_a_core_count_once(self):
        import paired_eval
        with tempfile.TemporaryDirectory() as tmp:
            sysfs = Path(tmp)
            for cpu in range(6):
                topology = sysfs / f"cpu{cpu}" / "topology"
                topology.mkdir(parents=True)
                (topology / "thread_siblings_list").write_text(f"{cpu % 3},{cpu % 3 + 3}\n")
            self.assertEqual(paired_eval.physical_cores(set(range(6)), sysfs), 3)
            self.assertEqual(paired_eval.physical_cores({0, 3, 4}, sysfs), 2)
            self.assertEqual(paired_eval.physical_cores({0, 7}, sysfs), os.cpu_count())


if __name__ == "__main__":
    unittest.main()
