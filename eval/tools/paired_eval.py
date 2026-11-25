#!/usr/bin/env python3
"""The paired runner: generate the problems of a set of arms over a goal list,
run the provers on them in paired rounds, and replay the outputs of each round
through the hook.  run-paired-eval.sh is its entry point and eval/README.md
("The paired runner") its documentation; the layout of its results is in
paired_layout.py."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import concurrent.futures as cf
import datetime
import fcntl
import hashlib
import os
import shlex
import shutil
import signal
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
EVAL = TOOLS.parent
REPO = EVAL.parent
sys.path.insert(0, str(TOOLS))

import paired_layout as layout  # noqa: E402
from paired_layout import Arm, LayoutError  # noqa: E402
from szs_status import SZS_STATUS_RE  # noqa: E402

MEASURE = TOOLS / "measure-cpu.py"
PREPARE_CORPUS = EVAL / "prepare-corpus.sh"
CELLS_ENV = layout.CELLS_ENV
# The definitions of a complete prover output and of a crash in a prover log
# that the grids apply (grid-engine.sh, _grid_validate_prover_run).
GRID_LIB = EVAL / "grid-checkpoint-lib.sh"
# The per-file compilation limit of a generation, as eval/frozen/README.md
# generates the frozen lists.
COMPILE_TIMEOUT = 5400
# The wall-clock backstop of one prover run, max(BACKSTOP_MIN_SECONDS,
# BACKSTOP_FACTOR * T) for the time limit T.  On a healthy run it never fires:
# htimeout kills Vampire, Z3 and CVC4 after T + 5 s of wall time
# (eval/atp/Makefile, KILLTIM), and E stops after T s of CPU time, which
# takes about k * T s of wall time when k provers share a core, so the factor
# allows six runs per core (--jobs at six times the number of cores); the
# minimum covers the start of make and of a prover on a loaded machine when T
# is small.  A run that reaches it is broken.
BACKSTOP_MIN_SECONDS = 60
BACKSTOP_FACTOR = 6
# The wall-clock backstop of the compilation of one source file in reconstr
# mode: REPLAY_BASE_SECONDS, the per-file limit of a generation, which bounds
# Rocq's checking of a healthy file, plus REPLAY_SECONDS for each prover
# output of the file's goals.  The hook bounds one replay by its pretactics,
# 1 s, and ReconstrLimit, 5 s by default, for each of its at most twelve
# batches: 61 s.  Twice that allows a preamble that doubles ReconstrLimit and
# the replay of the winning tactic in the compilation itself.  A compilation
# that reaches it is broken.  The parent's replay of the winning tactic, which
# makes the proof term, is not bounded by the hook at all.
REPLAY_BASE_SECONDS = COMPILE_TIMEOUT
REPLAY_SECONDS = 2 * (1 + 12 * 5)
# The cores one compilation in reconstr mode loads: the hook runs the tactics
# of a batch at once, one process each (Hhpartac.partac, called by
# run_tactics in src/plugin/hammer_main.ml), and each batch, the pretactics
# included, holds four tactics (reconstruction_tactics).  Workers that end
# early leave fewer running, so a compilation uses 2 to 4 cores: the replay
# stage runs --jobs // REPLAY_CORES compilations at a time.
REPLAY_CORES = 4
# Where Linux describes the CPUs and the threads that share a core.
SYSFS_CPU = Path("/sys/devices/system/cpu")


class Interrupted(Exception):
    """SIGINT or SIGTERM stopped the run."""


def backstop_seconds(atp_time: int) -> int:
    return max(BACKSTOP_MIN_SECONDS, BACKSTOP_FACTOR * atp_time)


def replay_backstop_seconds(outputs: int) -> int:
    return REPLAY_BASE_SECONDS + outputs * REPLAY_SECONDS


# ---------------------------------------------------------------------------
# Child processes

@dataclass
class Measured:
    """A command run under measure-cpu.py: its exit code, the CPU seconds of
    its process tree, its output (standard output and error), the number of
    its processes killed because they outlived it, and whether the backstop
    killed it."""

    code: int
    cpu: float
    output: str
    lingering: int
    backstop: bool

    def notes(self, wall_limit: float | None = None) -> str:
        """What measure-cpu.py had to do, as lines for a log."""
        lines = ""
        if self.lingering:
            lines += (f"-- measure-cpu.py: {self.lingering} processes were still running "
                      "after the command had exited, and were stopped with SIGKILL\n")
        if self.backstop:
            lines += (f"-- measure-cpu.py: the command had not exited after {wall_limit} s "
                      "of wall time, and its process tree was stopped with SIGKILL\n")
        return lines


class Processes:
    """The child processes of the run, each in a process group of its own, so
    that SIGINT or SIGTERM to the runner can stop them all."""

    def __init__(self) -> None:
        self.lock = threading.RLock()
        self.live: set[subprocess.Popen] = set()
        self.stopping = threading.Event()

    def stop(self, signum, frame) -> None:
        self.stopping.set()
        with self.lock:
            for process in list(self.live):
                self._terminate(process)

    @staticmethod
    def _terminate(process: subprocess.Popen) -> None:
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass

    def run(self, argv: list[str], **kwargs) -> tuple[int, str, str]:
        """Run ARGV to its end: its exit status and what it wrote to the
        pipes KWARGS gives it.  Raise Interrupted when the run is stopping,
        before or while ARGV runs."""
        with self.lock:
            if self.stopping.is_set():
                raise Interrupted
            process = subprocess.Popen(argv, start_new_session=True, **kwargs)
            self.live.add(process)
        if self.stopping.is_set():
            self._terminate(process)
        try:
            stdout, stderr = process.communicate()
        finally:
            with self.lock:
                self.live.discard(process)
        if self.stopping.is_set() and process.returncode != 0:
            raise Interrupted
        return process.returncode, stdout, stderr

    def run_measured(self, argv: list[str], wall_limit: float | None = None, **kwargs) -> Measured:
        """Run ARGV under measure-cpu.py, with its backstop at WALL_LIMIT
        seconds if given."""
        limit = [] if wall_limit is None else ["--wall-limit", str(wall_limit)]
        status, stdout, stderr = self.run(
            [sys.executable, "-B", str(MEASURE), *limit, *argv],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, **kwargs,
        )
        fields = stdout.split()
        if status != 0 or len(fields) != 5:
            raise LayoutError(f"measure-cpu.py failed on {' '.join(argv)}: {stderr.strip()}")
        return Measured(int(fields[0]), float(fields[1]) + float(fields[2]), stderr,
                        int(fields[3]), fields[4] == "1")


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True)


def head_commit() -> str:
    return git("rev-parse", "HEAD").stdout.strip()


def worktree_modified() -> bool:
    """Whether a tracked file of the worktree differs from HEAD."""
    return bool(git("status", "--porcelain", "--untracked-files=no").stdout.strip())


def tracked_unmodified(path: Path) -> bool:
    """Whether PATH is tracked by the repository and equal to its HEAD copy."""
    return (
        git("ls-files", "--error-unmatch", "--", str(path)).returncode == 0
        and git("diff", "--quiet", "HEAD", "--", str(path)).returncode == 0
    )


def physical_cores(cpus: set[int] | None = None, sysfs: Path = SYSFS_CPU) -> int:
    """The number of physical cores among CPUS, by default the CPUs this
    process may run on (os.sched_getaffinity): the distinct sets of hardware
    threads that share a core, topology/thread_siblings_list of each CPU
    under SYSFS.  Where that cannot be read, the number of CPUs
    (os.cpu_count)."""
    try:
        cpus = os.sched_getaffinity(0) if cpus is None else cpus
        siblings = {(sysfs / f"cpu{cpu}" / "topology" / "thread_siblings_list").read_text().strip()
                    for cpu in cpus}
    except (OSError, AttributeError):
        return os.cpu_count() or 1
    return len(siblings) or os.cpu_count() or 1


def now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


# ---------------------------------------------------------------------------
# What produced the results

def binary_identity(name: str, path: str | None = None) -> dict | None:
    """The file NAME resolves to on PATH (or on the search path PATH), with
    its symbolic links followed, and its sha256; for a wrapper script, the
    script itself.  None when NAME is not found."""
    found = shutil.which(name, path=path)
    if found is None:
        return None
    resolved = Path(found).resolve()
    return {"path": str(resolved), "sha256": layout.sha256_file(resolved)}


def prover_binaries(provers: list[str]) -> dict[str, dict | None]:
    """The identity of every binary the runs of PROVERS start, htimeout
    included, by name."""
    names = sorted({binary for prover in provers for binary in layout.PROVER_BINARIES[prover]})
    return {name: binary_identity(name) for name in names}


def tree_files(root: Path) -> list[Path]:
    files = []
    for directory, _, names in os.walk(root, followlinks=True):
        files += [Path(directory) / name for name in names]
    return sorted(files)


def plugin_identity(env: dict[str, str]) -> dict:
    """The plugin a generation in ENV runs: the version string of its rocq,
    its Rocq library directory (rocq c $COQFLAGS -where), and one digest over
    the installed CoqHammer files: the tree user-contrib/Hammer of that
    directory (the .vo, .glob and .v of both packages), the findlib
    directories coq-hammer and coq-hammer-tactics beside it (the plugins'
    .cmxs with their META and compiled interfaces), and the predict that ENV's
    PATH finds.  A part not found enters the digest as missing."""
    def rocq(*args: str) -> str:
        result = subprocess.run(["rocq", *args], env=env, capture_output=True, text=True)
        if result.returncode != 0:
            raise LayoutError(f"rocq {' '.join(args)} failed: {result.stderr.strip()}")
        return result.stdout.strip()

    version = rocq("--version")
    coqlib = Path(rocq("c", *shlex.split(env["COQFLAGS"]), "-where"))
    parts = {
        "Hammer": coqlib / "user-contrib" / "Hammer",
        "coq-hammer": coqlib.parent / "coq-hammer",
        "coq-hammer-tactics": coqlib.parent / "coq-hammer-tactics",
    }
    lines, missing, count = [], [], 0
    for name, root in parts.items():
        files = tree_files(root) if root.is_dir() else []
        if not files:
            missing.append(name)
        for path in files:
            lines.append(f"{name}/{path.relative_to(root)}\t{layout.sha256_file(path)}\n")
        count += len(files)
    predict = binary_identity("predict", env.get("PATH"))
    if predict is None:
        missing.append("predict")
    else:
        lines.append(f"predict\t{predict['sha256']}\n")
        count += 1
    lines += [f"{name}\tmissing\n" for name in missing]
    return {
        "rocq_version": version,
        "coqlib": str(coqlib),
        "predict": predict["path"] if predict else None,
        "files": count,
        "missing": missing,
        "digest": hashlib.sha256("".join(lines).encode()).hexdigest(),
    }


def same_plugin(first: dict, second: dict) -> bool:
    return (first["rocq_version"], first["digest"]) == (second["rocq_version"], second["digest"])


# ---------------------------------------------------------------------------
# The command line

@dataclass
class Config:
    argv: list[str]
    list_path: Path
    prepare: list[str]
    goals: list[str]
    out: Path
    arms: list[Arm]
    cells: list[str]
    provers: list[str]
    atp_time: int
    rounds: int
    mode: str
    jobs: int
    only_generate: bool
    cells_env: Path
    # The settings a result directory is bound to (see Run._check_settings).
    settings: dict = field(default_factory=dict)
    # The sha256 of each file of the harness (paired_layout.harness_identity).
    harness: dict = field(default_factory=dict)
    # The packages of the opam switch of the rocq on PATH
    # (paired_layout.installed_packages), or None.
    packages: dict | None = None


def positive(text: str) -> int:
    value = int(text)
    if value < 1:
        raise argparse.ArgumentTypeError(f"{text} is not a positive integer")
    return value


def parse_args(argv: list[str]) -> Config:
    parser = argparse.ArgumentParser(
        prog="run-paired-eval.sh",
        description="Generate the problems of arms over a goal list and run the "
        "provers on them in paired rounds (see eval/README.md, \"The paired runner\").",
    )
    parser.add_argument("--list", required=True, type=Path,
                        help="a goal list, such as eval/frozen/<list>.txt")
    parser.add_argument("--arms", required=True, type=Path,
                        help="ARMS.tsv: name, preamble, prefix, flag")
    parser.add_argument("--out", required=True, type=Path, help="the result directory")
    parser.add_argument("--rounds", type=positive, help="default: ROUNDS of cells.env")
    parser.add_argument("--cells", help="default: CELLS of cells.env")
    parser.add_argument("--provers", help='default: PROVERS of cells.env; "light" for PROVERS_LIGHT')
    parser.add_argument("--atp-time", type=positive, help="default: ATP_TIME of cells.env")
    parser.add_argument("--mode", choices=layout.MODES, default="plain")
    parser.add_argument("--jobs", type=positive, help="default: the number of physical cores")
    parser.add_argument("--only-generate", action="store_true")
    parser.add_argument("--external-arm", action="append", default=[], metavar="NAME=DIR")
    args = parser.parse_args(argv)

    env = layout.load_cells_env(CELLS_ENV)
    cells = (args.cells if args.cells is not None else env["CELLS"]).split()
    if not cells:
        raise LayoutError("--cells: no cell")
    for cell in cells:
        if cell not in layout.HOOK_CELLS:
            raise LayoutError(f"--cells: unknown cell {cell} (one of {' '.join(layout.HOOK_CELLS)})")
    if len(set(cells)) != len(cells):
        raise LayoutError("--cells: a cell is given twice")
    provers_text = args.provers if args.provers is not None else env["PROVERS"]
    provers = (env["PROVERS_LIGHT"] if provers_text == "light" else provers_text).split()
    if not provers or len(set(provers)) != len(provers):
        raise LayoutError("--provers: no prover, or a prover given twice")
    for prover in provers:
        if prover not in layout.PROVER_BINARIES:
            raise LayoutError(
                f"--provers: unknown prover {prover} (one of {' '.join(layout.PROVER_BINARIES)})")

    list_path = args.list.resolve()
    prepare, goals = layout.read_list(list_path)
    arms = layout.parse_arms_tsv(args.arms) + [
        layout.parse_external_arm(spec) for spec in args.external_arm]
    names = [arm.name for arm in arms]
    if len(set(names)) != len(names):
        raise LayoutError("an arm name is given twice")
    for arm in arms:
        if arm.legacy and args.mode == "intros":
            raise LayoutError(f"arm {arm.name}: --mode intros is refused for a legacy arm")
        if arm.prefix and not (prefix_path(arm) / "coq").is_dir():
            raise LayoutError(f"arm {arm.name}: no install prefix at {prefix_path(arm)} (no coq/ in it)")
    atp_time = args.atp_time or int(env["ATP_TIME"])
    jobs = args.jobs or physical_cores()
    config = Config(
        argv, list_path, prepare, goals, args.out.resolve(), arms, cells, provers, atp_time,
        args.rounds or int(env["ROUNDS"]), args.mode, jobs, args.only_generate, CELLS_ENV,
    )
    config.harness = layout.harness_identity()
    config.packages = layout.installed_packages(layout.switch_prefix(shutil.which("rocq")))
    config.settings = {
        "list_sha256": layout.sha256_file(list_path),
        "cells_env_sha256": layout.sha256_file(CELLS_ENV),
        "cells": cells,
        "provers": provers,
        "atp_time": atp_time,
        "mode": args.mode,
        "binaries": prover_binaries(provers),
        "harness_sha256": layout.harness_digest(config.harness),
        "jobs": jobs,
        "libraries_sha256": layout.libraries_digest(config.packages),
    }
    return config


def prefix_path(arm: Arm) -> Path:
    """An install prefix, relative to the root of the repository unless
    absolute."""
    return (REPO / arm.prefix).resolve()


def lock_directory(out: Path) -> tuple[int, bool]:
    """Create OUT if needed and take its lock for the life of this process:
    the descriptor, and whether OUT was created.  The descriptor is not
    inherited, so the lock dies with the runner."""
    created = not out.exists()
    out.mkdir(parents=True, exist_ok=True)
    fd = os.open(out / layout.LOCK, os.O_RDWR | os.O_CREAT | os.O_CLOEXEC, 0o644)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(fd)
        raise LayoutError(
            f"{out} is in use by another invocation of the runner or by a reader of its results "
            f"(one of them holds {out / layout.LOCK})"
        ) from None
    return fd, created


def release_new_directory(out: Path) -> None:
    """Remove the lock and OUT, created by a command that was then refused."""
    (out / layout.LOCK).unlink(missing_ok=True)
    try:
        out.rmdir()
    except OSError:
        pass


# ---------------------------------------------------------------------------
# The result directory and its manifest

class Run:
    def __init__(self, config: Config, processes: Processes) -> None:
        self.config = config
        self.out = config.out
        self.processes = processes
        self.dropped: list[str] = []
        # The arms whose plugin was checked for the replays of this command.
        self.replay_plugins: set[str] = set()
        self.manifest = self._open()
        # The index of this invocation in the manifest, which every row it
        # writes records.
        self.invocation = len(self.manifest["invocations"]) - 1
        self.names = [arm.name for arm in config.arms]
        for name in self.dropped:
            shutil.rmtree(layout.arm_dir(self.out, name), ignore_errors=True)

    def _open(self) -> dict:
        """The manifest of the result directory, created or checked against
        the command and then updated with it.  Nothing is written before
        every check has passed."""
        config = self.config
        out = self.out
        if (out / layout.MANIFEST).exists():
            manifest = layout.read_manifest(out)
            self._check_settings(manifest)
            self._check_rounds(manifest)
            self._bind_arms(manifest)
            self._verify_problems(manifest)
            self._check_external_sources(manifest)
        else:
            if any(entry.name != layout.LOCK for entry in out.iterdir()):
                raise LayoutError(f"{out} exists, is not empty and has no {layout.MANIFEST}")
            manifest = {
                "settings": config.settings,
                "rounds": config.rounds,
                "list": {
                    "path": str(config.list_path),
                    "sha256": config.settings["list_sha256"],
                    "tracked_unmodified": tracked_unmodified(config.list_path),
                    "prepare": config.prepare,
                    "goals": len(config.goals),
                },
                "cells_env": {
                    "path": str(config.cells_env),
                    "sha256": config.settings["cells_env_sha256"],
                    "tracked_unmodified": tracked_unmodified(config.cells_env),
                },
                "arms": [{"definition": arm.definition(), "generation": None} for arm in config.arms],
                "invocations": [],
                "harness": config.harness,
                "packages": config.packages,
            }
        generators = {arm.name for arm in layout.manifest_arms(manifest) if not arm.external}
        for arm in config.arms:
            if arm.external and arm.based_on not in generators:
                raise LayoutError(
                    f"external arm {arm.name}: its {layout.BASED_ON} names {arm.based_on}, "
                    "which is not a generated arm of this run"
                )
        self._check_plugin(manifest)
        if not (out / layout.LIST_COPY).exists():
            shutil.copyfile(config.list_path, out / layout.LIST_COPY)
        manifest["rounds"] = config.rounds
        manifest["invocations"].append({
            "argv": config.argv, "commit": head_commit(), "worktree_modified": worktree_modified(),
            "started": now(), "rounds": config.rounds, "jobs": config.jobs,
        })
        layout.write_manifest(out, manifest)
        return manifest

    def _check_rounds(self, manifest: dict) -> None:
        """Refuse fewer rounds than the recorded number, and more rounds
        unless the command names every arm of the directory: the rounds are
        those of every arm."""
        rounds = layout.manifest_rounds(manifest)
        if self.config.rounds < rounds:
            raise LayoutError(
                f"{self.out} has {rounds} rounds, this command asks for {self.config.rounds}; "
                f"give --rounds {rounds} or more"
            )
        named = {arm.name for arm in self.config.arms}
        missing = [name for name in layout.generated_arms(manifest) if name not in named]
        if self.config.rounds > rounds and missing:
            raise LayoutError(
                f"{self.out} has {rounds} rounds of every arm, and --rounds {self.config.rounds} "
                f"extends every arm, but this command does not name its arms {' '.join(missing)}; "
                "name every arm of the directory, or run a further block for some arms in a new "
                "output directory with those arms"
            )

    def _check_settings(self, manifest: dict) -> None:
        """Refuse a command whose settings differ from the recorded ones: a
        harness file, by its hash, --jobs and the versions of the installed
        libraries included.  A binary is
        compared by its identity; one that was not found when it was
        recorded is recorded once it is found."""
        recorded = manifest["settings"]
        for key, value in self.config.settings.items():
            if key == "binaries" or recorded[key] == value:
                continue
            if key == "harness_sha256":
                files = layout.harness_differences(manifest["harness"], self.config.harness)
                raise LayoutError(
                    f"{self.out} was made by another harness: {' '.join(files)} of eval/ differ from "
                    "the files its rows were made with; use another --out"
                )
            if key == "jobs":
                raise LayoutError(
                    f"{self.out} was run with --jobs {recorded[key]}, this command gives {value}: the "
                    f"measured times of a directory are comparable only under one load; give --jobs "
                    f"{recorded[key]} or use another --out"
                )
            if key == "libraries_sha256":
                changes = layout.library_differences(manifest["packages"], self.config.packages)
                if manifest["packages"] is None:
                    changes.insert(0, "its manifest records no installed packages "
                                   f"(no {layout.SWITCH_STATE})")
                if self.config.packages is None:
                    changes.insert(0, f"this command reads no installed packages (no {layout.SWITCH_STATE} "
                                   "beside the bin of rocq)")
                raise LayoutError(
                    f"{self.out} was made against other installed libraries: {', '.join(changes)}; "
                    "use another --out"
                )
            raise LayoutError(
                f"{self.out} was run with {key} {recorded[key]!r}, "
                f"this command gives {value!r}; use another --out"
            )
        for name, identity in self.config.settings["binaries"].items():
            before = recorded["binaries"].get(name)
            if before is None:
                recorded["binaries"][name] = identity
            elif identity is not None and identity != before:
                raise LayoutError(
                    f"{self.out} was run with {name} {before['path']} (sha256 {before['sha256']}), "
                    f"this command finds {identity['path']} (sha256 {identity['sha256']}); "
                    "use another --out"
                )

    def _bind_arms(self, manifest: dict) -> None:
        """Match the command's arms with the manifest's.  An arm is bound to
        its definition once its generation has finished; an arm whose
        generation never finished takes the command's definition, and is
        dropped when the command does not name it.  An external arm whose
        source is gone is the one the manifest records."""
        entries = {entry["definition"]["name"]: entry for entry in manifest["arms"]}
        arms = []
        for arm in self.config.arms:
            entry = entries.get(arm.name)
            recorded = Arm(**entry["definition"]) if entry else None
            bound = entry is not None and entry["generation"] is not None
            if arm.external and not Path(arm.source).is_dir():
                if not bound or recorded.source != arm.source:
                    raise LayoutError(f"external arm {arm.name}: no directory {arm.source}")
                arm = recorded
            if entry is None:
                manifest["arms"].append({"definition": arm.definition(), "generation": None})
            elif recorded != arm:
                if bound:
                    raise LayoutError(
                        f"arm {arm.name} of {self.out} is defined as {recorded.definition()}, "
                        f"this command defines it as {arm.definition()}; give a new arm a new name"
                    )
                print(f"arm {arm.name}: its generation never finished; it takes the definition "
                      f"of this command, {arm.definition()}", flush=True)
                entry["definition"] = arm.definition()
            arms.append(arm)
        self.config.arms = arms
        named = {arm.name for arm in arms}
        for entry in list(manifest["arms"]):
            name = entry["definition"]["name"]
            if entry["generation"] is None and name not in named:
                print(f"arm {name}: its generation never finished and this command does not "
                      "name it; it is dropped from the manifest", flush=True)
                manifest["arms"].remove(entry)
                self.dropped.append(name)

    def _verify_problems(self, manifest: dict) -> None:
        """Refuse a result directory whose problems or hooked sources are not
        those its rows were run on and replayed with."""
        start = time.monotonic()
        problem = layout.inconsistency(self.out, manifest, layout.read_tables(self.out))
        if problem:
            raise LayoutError(f"{problem}; use another --out")
        print(f"verified the problems and sources of {len(layout.generated_arms(manifest))} arms in "
              f"{time.monotonic() - start:.1f} s", flush=True)

    def _check_external_sources(self, manifest: dict) -> None:
        """An external arm's problems are its copy; a source that still
        exists must still hold them."""
        generated = set(layout.generated_arms(manifest))
        for arm in self.config.arms:
            if arm.external and arm.name in generated and Path(arm.source).is_dir():
                recorded = self.entry_of(manifest, arm.name)["generation"]["source_digest"]
                if recorded != self._external_digest(arm):
                    raise LayoutError(
                        f"external arm {arm.name}: the problems of {arm.source} changed since "
                        "they were copied; give the changed problems a new arm name"
                    )

    def _check_plugin(self, manifest: dict) -> None:
        """Refuse to generate an arm of the workspace plugin when another
        arm was generated with a different one."""
        pending = [
            arm for arm in self.config.arms
            if not arm.external and not arm.prefix
            and self.entry_of(manifest, arm.name)["generation"] is None
        ]
        finished = [
            (entry["definition"]["name"], entry["generation"]["plugin"]) for entry in manifest["arms"]
            if entry["generation"] is not None and not entry["definition"]["source"]
            and not entry["definition"]["prefix"]
        ]
        if not pending or not finished:
            return
        identity = plugin_identity(self._environment(pending[0]))
        for name, plugin in finished:
            if not same_plugin(identity, plugin):
                raise LayoutError(
                    f"arm {pending[0].name}: the plugin of the workspace (digest {identity['digest']}, "
                    f"{identity['rocq_version'].splitlines()[0]}) is not the one that generated arm "
                    f"{name} (digest {plugin['digest']}, {plugin['rocq_version'].splitlines()[0]}); "
                    "two builds are compared through arms with an install prefix"
                )

    @staticmethod
    def entry_of(manifest: dict, name: str) -> dict:
        return next(entry for entry in manifest["arms"] if entry["definition"]["name"] == name)

    def entry(self, name: str) -> dict:
        return self.entry_of(self.manifest, name)

    def all_names(self) -> list[str]:
        return [arm.name for arm in layout.manifest_arms(self.manifest)]

    def generated(self, name: str) -> bool:
        return self.entry(name)["generation"] is not None

    # -----------------------------------------------------------------------
    # Generation

    def generate(self) -> None:
        errors: dict[str, int] = {}
        try:
            for arm in self.config.arms:
                if not self.generated(arm.name):
                    errors[arm.name] = self._generate_arm(arm)
        finally:
            for name, count in errors.items():
                print(f"arm {name}: {count} goals with a translation error; see "
                      f"{layout.generation_tsv(self.out, name)}", flush=True)

    def _generate_arm(self, arm: Arm) -> int:
        """Generate ARM, or copy it if external, and bind it: the number of
        its goals with a translation error."""
        print(f"generating arm {arm.name}", flush=True)
        directory = layout.arm_dir(self.out, arm.name)
        if directory.exists():
            shutil.rmtree(directory)
        directory.mkdir()
        record = self._copy_external(arm) if arm.external else self._generate(arm)
        rows = self._problem_rows(arm)
        layout.write_tsv(layout.problems_tsv(self.out, arm.name), layout.PROBLEMS_COLUMNS, rows)
        if not arm.external:
            layout.write_tsv(layout.sources_tsv(self.out, arm.name), layout.SOURCES_COLUMNS,
                             layout.source_rows(layout.work_dir(self.out, arm.name)))
        unhooked = layout.unhooked_goals(self.out, arm.name, layout.replay_source(arm))
        if unhooked:
            raise LayoutError(
                f"arm {arm.name}: {len(unhooked)} goals of its problems have no hook in the sources "
                f"of arm {layout.replay_source(arm)}, so no compilation would replay their outputs: "
                f"{layout.named(unhooked)}"
            )
        errors = self._record_reasons(arm, rows)
        record.update({
            "commit": head_commit(), "worktree_modified": worktree_modified(),
            "finished": now(), "problems": len(rows),
        })
        self.entry(arm.name)["generation"] = record
        layout.write_manifest(self.out, self.manifest)
        print(f"generated arm {arm.name}: {len(rows)} problems", flush=True)
        return errors

    def _record_reasons(self, arm: Arm, rows: list[dict]) -> int:
        """Write ARM's generation.tsv, the reason of every goal of the list
        and cell from the problems ROWS and the logs of the compilations,
        and fail the generation when a reason is one of FAILED_GENERATION:
        the number of goals with a translation error."""
        logs = None if arm.external else layout.arm_goal_logs(self.out, arm.name)
        reasons = layout.generation_rows(self.config.goals, self.config.cells,
                                         {(row["cell"], row["goal"]) for row in rows}, logs, arm.legacy)
        table = layout.generation_tsv(self.out, arm.name)
        layout.write_tsv(table, layout.GENERATION_COLUMNS, reasons)
        failed = [f"{row['goal']} {row['cell']} {row['reason']}"
                  + (f" ({row['notice']})" if row["notice"] != layout.NONE else "")
                  for row in reasons if row["reason"] in layout.FAILED_GENERATION]
        if failed:
            raise LayoutError(
                f"generation of arm {arm.name} failed: {len(failed)} cells of goals have no problem for "
                f"a reason that is not the translation's: {layout.named(failed)}; see {table} and "
                f"{layout.work_dir(self.out, arm.name) / 'logs' / 'atp'}"
            )
        return len({row["goal"] for row in reasons if row["reason"] == layout.TRANSLATION_ERROR})

    def _environment(self, arm: Arm) -> dict[str, str]:
        env = dict(os.environ)
        env["COQHAMMER_HOOK_PREAMBLE"] = arm.preamble
        env["COQFLAGS"] = ""
        if arm.prefix:
            prefix = prefix_path(arm)
            env["COQFLAGS"] = f"-coqlib {prefix / 'coq'}"
            env["PATH"] = f"{prefix / 'bin'}{os.pathsep}{env.get('PATH', '')}"
        if arm.legacy:
            env.pop("COQHAMMER_HOOK_CELLS", None)
        else:
            env["COQHAMMER_HOOK_CELLS"] = " ".join(self.config.cells)
        return env

    def _hook_mode(self, mode: str) -> str:
        """The line of coqhammer.opt for MODE in the run's mode."""
        return f"{mode} intros" if self.config.mode == "intros" else mode

    def _logged(self, log: Path, argv: list[str], **kwargs) -> None:
        with open(log, "a") as stream:
            stream.write(f"$ {' '.join(argv)}\n")
            stream.flush()
            status, _, _ = self.processes.run(argv, stdout=stream, stderr=subprocess.STDOUT, **kwargs)
        if status != 0:
            raise LayoutError(f"{' '.join(argv)} failed with status {status}; see {log}")

    def _generate(self, arm: Arm) -> dict:
        config = self.config
        directory = layout.arm_dir(self.out, arm.name)
        work = layout.work_dir(self.out, arm.name)
        work.mkdir()
        log = directory / "generation.log"
        env = self._environment(arm)
        plugin = plugin_identity(env)
        self._logged(
            log, [str(PREPARE_CORPUS), *config.prepare[1:], "--work-dir", str(work)],
            cwd=EVAL, env=env,
        )
        self._logged(
            log, [sys.executable, "-B", str(TOOLS / "keep-hooks.py"), str(config.list_path)],
            cwd=work, env=env,
        )
        opt = self._hook_mode("gen-atp")
        (work / "coqhammer.opt").write_text(opt + "\n")
        argv = compile_command(work, COMPILE_TIMEOUT, "-k", "-j", str(config.jobs), "atp")
        start = time.monotonic()
        measured = self.processes.run_measured(argv, env=env)
        wall = time.monotonic() - start
        with open(log, "a") as stream:
            stream.write(f"$ {' '.join(argv)}\n{measured.output}{measured.notes()}")
        if measured.code != 0:
            raise LayoutError(
                f"generation of arm {arm.name} failed (make status {measured.code}); "
                f"see {log} and {work / 'logs' / 'atp'}"
            )
        (work / "coqhammer.opt").unlink()
        generated = work / "atp" / "problems"
        present = {path.name for path in generated.iterdir()} if generated.is_dir() else set()
        if not arm.legacy and present - set(config.cells):
            raise LayoutError(f"arm {arm.name}: the hook wrote cells it was not given: "
                              f"{sorted(present - set(config.cells))}")
        for cell in config.cells:
            destination = layout.problems_dir(self.out, arm.name, cell)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if cell in present:
                os.replace(generated / cell, destination)
            else:
                destination.mkdir()
        shutil.rmtree(work / "atp", ignore_errors=True)
        return {
            "wall_seconds": round(wall, 3),
            "cpu_seconds": round(measured.cpu, 3),
            "coqhammer_opt": opt,
            "hook_cells": None if arm.legacy else env["COQHAMMER_HOOK_CELLS"],
            "coqflags": env["COQFLAGS"],
            "coqhammer_environment": {name: value for name, value in sorted(env.items())
                                      if name.startswith("COQHAMMER_")},
            "plugin": plugin,
        }

    def _external_files(self, arm: Arm):
        """The problem files of an external arm's source, by requested cell."""
        source = Path(arm.source)
        for cell in self.config.cells:
            directory = source / cell
            if not directory.is_dir():
                raise LayoutError(f"external arm {arm.name}: no cell directory {directory}")
            for path in sorted(directory.iterdir()):
                if path.is_file() and path.suffix in (".p", ".prov", ".meta"):
                    yield cell, path

    def _external_digest(self, arm: Arm) -> str:
        lines = "".join(
            f"{cell}/{path.name}\t{layout.sha256_file(path)}\n" for cell, path in self._external_files(arm)
        )
        return hashlib.sha256(lines.encode()).hexdigest()

    def _copy_external(self, arm: Arm) -> dict:
        for cell in self.config.cells:
            layout.problems_dir(self.out, arm.name, cell).mkdir(parents=True)
        for cell, path in self._external_files(arm):
            shutil.copyfile(path, layout.problems_dir(self.out, arm.name, cell) / path.name)
        (layout.arm_dir(self.out, arm.name) / layout.BASED_ON).write_text(arm.based_on + "\n")
        return {"source_digest": self._external_digest(arm), "wall_seconds": None, "cpu_seconds": None}

    def _problem_rows(self, arm: Arm) -> list[dict]:
        rows = []
        for cell in self.config.cells:
            for path in sorted(layout.problems_dir(self.out, arm.name, cell).glob("*.p")):
                row = layout.problem_row(cell, path)
                if row["prov_sha256"] == layout.ABSENT and not (arm.legacy or arm.external):
                    raise LayoutError(f"arm {arm.name}: {path} has no provenance sidecar")
                rows.append(row)
        return rows

    # -----------------------------------------------------------------------
    # Prover rounds

    def _open_table(self, name: str, columns: tuple[str, ...]) -> int:
        """A descriptor that appends to the table NAME of the directory,
        created with its header if needed and without the partial last line
        an interrupted append may have left."""
        path = self.out / name
        if not path.exists():
            layout.write_atomic(path, ("\t".join(columns) + "\n").encode())
        data = path.read_bytes()
        if not data.endswith(b"\n"):
            keep = data.rfind(b"\n") + 1
            print(f"dropping the partial last line of {path}: {data[keep:]!r}", flush=True)
            with open(path, "r+b") as stream:
                stream.truncate(keep)
        return os.open(path, os.O_WRONLY | os.O_APPEND)

    @staticmethod
    def _append(fd: int, columns: tuple[str, ...], row: dict) -> None:
        """Append ROW in one write, and make it durable before going on."""
        os.write(fd, layout.tsv_line(columns, row).encode())
        os.fsync(fd)

    def rounds(self) -> None:
        self.problems = {
            name: {(row["cell"], row["goal"]): row for row in layout.read_problems(self.out, name)}
            for name in layout.generated_arms(self.manifest)
        }
        self.runs_fd = self._open_table(layout.RUNS, layout.RUNS_COLUMNS)
        try:
            for round_number in range(1, layout.manifest_rounds(self.manifest) + 1):
                self.round(round_number)
        finally:
            os.close(self.runs_fd)

    def append(self, row: dict) -> None:
        self._append(self.runs_fd, layout.RUNS_COLUMNS, row)

    def round(self, round_number: int) -> None:
        if self.processes.stopping.is_set():
            raise Interrupted
        config = self.config
        last = layout.last_runs(self.out)
        finished = {
            key: row for key, row in last.items()
            if key[1] == round_number and layout.row_is_finished(self.out, row, last)
        }
        order = [name for name in layout.rotated(self.all_names(), round_number) if name in self.problems]
        scheduled = set(self.names)
        jobs: list[Job] = []
        ties: list[tuple[str, dict]] = []
        for cell in config.cells:
            goals = sorted({goal for name in order for (c, goal) in self.problems[name] if c == cell})
            for prover in config.provers:
                for goal in goals:
                    groups: dict[str, list[str]] = {}
                    for name in order:
                        problem = self.problems[name].get((cell, goal))
                        if problem is not None:
                            groups.setdefault(problem["sha256"], []).append(name)
                    for sha, members in groups.items():
                        rows = {name: finished.get((name, round_number, cell, prover, goal))
                                for name in members}
                        pending = [name for name in members if name in scheduled and rows[name] is None]
                        if not pending:
                            continue
                        source = next((rows[name] for name in members
                                       if rows[name] is not None and rows[name]["kind"] == "run"), None)
                        if source is not None:
                            ties += [(name, source) for name in pending]
                        else:
                            jobs.append(Job(
                                pending[0], pending[1:], round_number, cell, prover, goal, sha,
                                order.index(pending[0]),
                            ))
        jobs.sort(key=lambda job: (job.position, config.cells.index(job.cell),
                                   config.provers.index(job.prover), job.goal))
        print(
            f"round {round_number}: order {' '.join(order)}; {len(jobs)} prover runs, "
            f"{len(ties) + sum(len(job.ties) for job in jobs)} tied cells",
            flush=True,
        )
        for name, source in ties:
            self.tie(name, source)
        for job in jobs:
            self._prepare_work(job.arm, round_number, job.cell)
        self._execute(jobs, self.run_job, self._record_run, config.jobs)
        for name in scheduled & set(order):
            shutil.rmtree(layout.round_dir(self.out, name, round_number) / "prover-work", ignore_errors=True)

    def _prepare_work(self, arm: str, round_number: int, cell: str) -> None:
        work = layout.round_dir(self.out, arm, round_number) / "prover-work" / cell
        link = work / "i" / "f"
        if not link.is_symlink():
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(os.path.relpath(layout.problems_dir(self.out, arm, cell), link.parent))
        (work / "logs").mkdir(exist_ok=True)

    def _execute(self, jobs: list, work, record, workers: int) -> None:
        """WORK(job) for each of JOBS, WORKERS of them at a time, started in
        the order of JOBS, and RECORD(job, result) for each result, in the
        order they end.  A job that SIGINT or SIGTERM stopped has no result;
        an error stops the others and is raised once they have ended."""
        with cf.ThreadPoolExecutor(workers) as pool:
            futures = {pool.submit(work, job): job for job in jobs}
            error: BaseException | None = None
            while futures:
                done, _ = cf.wait(futures, timeout=1, return_when=cf.FIRST_COMPLETED)
                if self.processes.stopping.is_set():
                    for future in futures:
                        future.cancel()
                for future in done:
                    job = futures.pop(future)
                    if future.cancelled():
                        continue
                    try:
                        result = future.result()
                    except Interrupted:
                        continue
                    except BaseException as exception:  # stop the other jobs, then report it
                        error = error or exception
                        self.processes.stop(None, None)
                        continue
                    record(job, result)
            if error is not None:
                raise error
        if self.processes.stopping.is_set():
            raise Interrupted

    def _record_run(self, job: Job, row: dict) -> None:
        self.append(row)
        for name in job.ties:
            self.tie(name, row)

    def run_job(self, job: Job) -> dict:
        """Run one prover on one problem with the command line of
        eval/atp/Makefile, and judge the run as the grids do: the row of the
        run.  The run's log, what make printed, is appended to the cell's log
        when it is not empty or the run did not finish."""
        config = self.config
        path = layout.problems_dir(self.out, job.arm, job.cell) / f"{job.goal}.p"
        if layout.sha256_file(path) != job.sha:
            raise LayoutError(f"{path} differs from its row in {layout.problems_tsv(self.out, job.arm)}")
        row = {
            "arm": job.arm, "round": job.round, "cell": job.cell, "prover": job.prover,
            "goal": job.goal, "problem_sha256": job.sha,
            "prov_sha256": self.problems[job.arm][(job.cell, job.goal)]["prov_sha256"],
            "output_sha256": layout.NONE, "status": layout.INFRASTRUCTURE_MISSING,
            "cpu_seconds": layout.NONE, "kind": "run", "source_arm": job.arm,
            "invocation": self.invocation,
        }
        stored = layout.output_path(self.out, job.arm, job.round, job.prover, job.cell, job.goal)
        stored.unlink(missing_ok=True)
        missing = [binary for binary in ("make", *layout.PROVER_BINARIES[job.prover])
                   if shutil.which(binary) is None]
        if missing:
            log = layout.run_log_path(self.out, job.arm, job.round, job.prover, job.cell, job.goal)
            keep_log(log, f"not on PATH: {' '.join(missing)}\n", False)
            return row
        work = layout.round_dir(self.out, job.arm, job.round) / "prover-work" / job.cell
        produced = work / "o" / job.prover / f"{job.goal}.p"
        produced.unlink(missing_ok=True)
        limit = backstop_seconds(config.atp_time)
        measured = self.processes.run_measured([
            "make", "--no-print-directory", "-C", str(work), "-f", str(EVAL / "atp" / "Makefile"),
            f"TIM={config.atp_time}", "FFILES=", str(produced.relative_to(work)),
        ], wall_limit=limit)
        judged = work / "logs" / f"{job.prover}-{job.goal}.log"
        judged.write_text(measured.output)
        complete = not measured.backstop and run_is_complete(job.prover, judged, produced)
        text = f"make status {measured.code}\n{measured.output}{measured.notes(limit)}"
        if not complete and produced.is_file():
            text += f"-- the output of the run:\n{produced.read_text(errors='replace')}"
        log = layout.run_log_path(self.out, job.arm, job.round, job.prover, job.cell, job.goal)
        keep_log(log, text, complete)
        if not complete:
            return row
        stored.parent.mkdir(parents=True, exist_ok=True)
        os.replace(produced, stored)
        match = SZS_STATUS_RE.search(stored.read_text(errors="replace"))
        row.update({
            "output_sha256": layout.sha256_file(stored),
            "status": match.group(1) if match else layout.NO_STATUS,
            "cpu_seconds": f"{measured.cpu:.3f}",
        })
        return row

    def tie(self, name: str, source: dict) -> None:
        """Record NAME's cell as tied to the run SOURCE, with a copy of its
        output: the output hash, the status and the CPU time are the
        source's, the problem hash is equal, and the sidecar hash is that of
        NAME's own sidecar.  The row records the invocation that writes it.
        A cell tied to an infrastructure-missing run is infrastructure-missing
        too, and has no output."""
        stored = layout.output_path(self.out, name, int(source["round"]), source["prover"],
                                    source["cell"], source["goal"])
        if source["status"] == layout.INFRASTRUCTURE_MISSING:
            stored.unlink(missing_ok=True)
        else:
            stored.parent.mkdir(parents=True, exist_ok=True)
            tmp = stored.with_name(f".{stored.name}.tmp")
            shutil.copyfile(layout.stored_output(self.out, source), tmp)
            os.replace(tmp, stored)
        own = self.problems[name][(source["cell"], source["goal"])]
        self.append(dict(source, arm=name, prov_sha256=own["prov_sha256"], kind="tied",
                         source_arm=source["arm"], invocation=self.invocation))

    # -----------------------------------------------------------------------
    # Reconstruction

    def replays(self) -> None:
        """Replay the stored outputs of every round through the hook, round
        after round, in the compilations of expected_replays that are not
        finished; an arm is replayed in a round once all its cells of the
        round are finished."""
        expected = layout.expected_replays(self.out, self.manifest)
        cells: dict[tuple, list[tuple]] = {}
        for key in layout.expected_cells(self.out, self.manifest):
            cells.setdefault(key[:2], []).append(key)
        self.replays_fd = self._open_table(layout.REPLAYS, layout.REPLAYS_COLUMNS)
        try:
            for round_number in range(1, layout.manifest_rounds(self.manifest) + 1):
                self.replay_round(
                    round_number, [replay for replay in expected if replay.round == round_number], cells)
        finally:
            os.close(self.replays_fd)

    def replay_round(self, round_number: int, expected: list[layout.Replay],
                     cells: dict[tuple, list[tuple]]) -> None:
        if self.processes.stopping.is_set():
            raise Interrupted
        last = layout.last_runs(self.out)
        lines = layout.run_lines(self.out)
        done = layout.last_replays(self.out)
        ready = {
            name for name in self.names
            if all(key in last and layout.row_is_finished(self.out, last[key], last)
                   for key in cells.get((name, round_number), ()))
        }
        order = layout.rotated(self.all_names(), round_number)
        unfinished = [
            replay for replay in expected if replay.arm in self.names and not (
                replay.key in done
                and layout.replay_is_finished(self.out, done[replay.key], replay, last, lines))
        ]
        # File-major, the arms of a file in the order of the round, so that
        # the compilations of a file in the different arms run side by side.
        pending = sorted((replay for replay in unfinished if replay.arm in ready),
                         key=lambda replay: (replay.file, order.index(replay.arm)))
        waiting = len(unfinished) - len(pending)
        workers = max(1, self.config.jobs // REPLAY_CORES)
        print(f"round {round_number}: {len(pending)} replay compilations, {workers} at a time"
              f"{f', {waiting} waiting for unfinished cells' if waiting else ''}", flush=True)
        try:
            for name in sorted({replay.arm for replay in pending}):
                self._check_replay_plugin(name)
                self._prepare_replay(name, round_number)
            self._execute(
                pending, lambda replay: self.replay_file(replay, last, lines),
                lambda replay, row: self._append(self.replays_fd, layout.REPLAYS_COLUMNS, row),
                workers,
            )
        finally:
            for name in self.names:
                shutil.rmtree(layout.replay_work_dir(self.out, name, round_number), ignore_errors=True)

    def arm(self, name: str) -> Arm:
        return Arm(**self.entry(name)["definition"])

    def _replay_environment(self, name: str) -> dict[str, str]:
        """The environment that replays arm NAME: that of its replay_source,
        whose sources it compiles."""
        return self._environment(self.arm(layout.replay_source(self.arm(name))))

    def _check_replay_plugin(self, name: str) -> None:
        """Refuse to replay arm NAME with a plugin other than the one that
        generated its replay_source."""
        source = layout.replay_source(self.arm(name))
        if source in self.replay_plugins:
            return
        identity = plugin_identity(self._replay_environment(name))
        recorded = self.entry(source)["generation"]["plugin"]
        if not same_plugin(identity, recorded):
            raise LayoutError(
                f"arm {name}: the plugin that would replay it (digest {identity['digest']}, "
                f"{identity['rocq_version'].splitlines()[0]}) is not the one that generated arm "
                f"{source} (digest {recorded['digest']}, {recorded['rocq_version'].splitlines()[0]}); "
                "replay it with that plugin installed"
            )
        self.replay_plugins.add(source)

    def _prepare_replay(self, name: str, round_number: int) -> None:
        """The working directory of the compilations of arm NAME in a round,
        made afresh: a problems/ tree of symbolic links to the .v and .conf
        files of the arm's replay_source, what eval/Makefile reads, so that
        the compiled files are written beside the links and not beside the
        sources; atp/ and out/, links to the round's own; and the hook's
        coqhammer.opt."""
        work = layout.replay_work_dir(self.out, name, round_number)
        shutil.rmtree(work, ignore_errors=True)
        sources = layout.work_dir(self.out, layout.replay_source(self.arm(name))) / "problems"
        for path in sorted(sources.rglob("*")):
            if path.suffix in (".v", ".conf") and path.is_file():
                link = work / "problems" / path.relative_to(sources)
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(os.path.relpath(path, link.parent))
        (layout.round_dir(self.out, name, round_number) / "out").mkdir(parents=True, exist_ok=True)
        for entry in ("atp", "out"):
            (work / entry).symlink_to(Path("..") / entry)
        (work / "coqhammer.opt").write_text(self._hook_mode("reconstr") + "\n")

    def replay_file(self, replay: layout.Replay, last: dict[tuple, dict], lines: dict[tuple, int]) -> dict:
        """Compile the file of REPLAY in reconstr mode with the rule of
        eval/Makefile, and judge the compilation: the row of the replay.  The
        results of the file's goals from an earlier attempt are removed
        first.  What make and the compilation printed is appended to the
        file's log, with the replays the hook did not account for."""
        work = layout.replay_work_dir(self.out, replay.arm, replay.round)
        log = layout.replay_log_path(self.out, replay.arm, replay.round, replay.file)
        # eval/Makefile writes the output of the compilation to the target,
        # which has the path under the working directory that the kept log
        # has under the round's directory.
        target = work / log.relative_to(layout.round_dir(self.out, replay.arm, replay.round))
        for path in layout.replay_results(self.out, replay):
            path.unlink()
        limit = replay_backstop_seconds(len(replay.inputs))
        # The supervisor of eval/Makefile stops the compilation at LIMIT and
        # says so in its output; measure-cpu.py's backstop, a minute later,
        # only if the supervisor itself hangs.
        wall_limit = limit + BACKSTOP_MIN_SECONDS
        start = time.monotonic()
        measured = self.processes.run_measured(
            compile_command(work, limit, "FFILES=", str(target.relative_to(work))),
            wall_limit=wall_limit, env=self._replay_environment(replay.arm),
        )
        wall = time.monotonic() - start
        output = target.read_text(errors="replace") if target.is_file() else ""
        count = layout.count_replays(self.out, replay, last, output)
        compiled = measured.code == 0 and not measured.backstop and count.finished
        text = f"make status {measured.code}\n{measured.output}{measured.notes(wall_limit)}"
        if output:
            text += f"-- the output of the compilation:\n{output}"
        if measured.code == 0 and not measured.backstop:
            for what, names in (
                ("not attempted, though its status is one the plugin replays", count.missing),
                ("attempted, with neither a result nor the hook's error notice", count.unexplained),
                ("attempted, but not an output of the file the run gives the plugin, or attempted twice",
                 count.unexpected),
            ):
                text += "".join(f"-- replay {prover}-{cell}/{goal}: {what}\n"
                                for prover, cell, goal in names)
            text += "".join(f"-- result {path}: not a result of the goal and the output of its path\n"
                            for path in count.mismatched)
        keep_log(log, text, compiled)
        row = {
            "arm": replay.arm, "round": replay.round, "file": replay.file,
            "inputs_sha256": layout.replay_inputs_digest(replay, last, lines),
            "outputs_sha256": layout.NONE, "status": layout.INFRASTRUCTURE_MISSING,
            "cpu_seconds": layout.NONE, "wall_seconds": layout.NONE,
            "replays": layout.NONE, "no_result": layout.NONE, "unreplayed_contradictory": layout.NONE,
            "invocation": self.invocation,
        }
        if compiled:
            row.update({
                "outputs_sha256": layout.replay_outputs_digest(self.out, replay),
                "status": layout.COMPILED,
                "cpu_seconds": f"{measured.cpu:.3f}", "wall_seconds": f"{wall:.3f}",
                "replays": count.replays, "no_result": count.no_result,
                "unreplayed_contradictory": count.unreplayed_contradictory,
            })
        return row

    # -----------------------------------------------------------------------
    # The verdict

    def verdict(self, stop: str | None) -> int:
        """Print the final line, and return the exit status: 0 for a complete
        run, 1 otherwise.  STOP is why the command stopped early: None,
        "interrupted" or "error"."""
        config = self.config
        if config.only_generate:
            ungenerated = [name for name in self.all_names() if not self.generated(name)]
            if not ungenerated and stop is None:
                print(f"paired run generated: {config.out}", flush=True)
                return 0
            details = [f"arms not generated: {' '.join(ungenerated)}"]
        else:
            state = layout.completeness(self.out, self.manifest)
            if state.complete and stop is None:
                print(f"paired run complete: {config.out}: {state.expected} cells of "
                      f"{len(self.all_names())} arms in {layout.manifest_rounds(self.manifest)} rounds, "
                      f"{state.replays_expected} replay compilations", flush=True)
                return 0
            details = layout.completeness_details(state)
        if stop == "interrupted":
            details.append("interrupted; the same command resumes it")
        elif stop == "error":
            details.append("stopped by the error above")
        else:
            details.append("the same command runs the unfinished cells and compilations again")
        print(f"paired run incomplete: {config.out}: {'; '.join(details)}", flush=True)
        return 1


def keep_log(log: Path, text: str, complete: bool) -> None:
    """Append to LOG, which keeps every attempt of a cell or of a
    compilation, the TEXT of one attempt under a line with its time and
    whether it finished; nothing for a finished attempt that printed
    nothing but make's status 0."""
    if complete and text == "make status 0\n":
        return
    log.parent.mkdir(parents=True, exist_ok=True)
    verdict = "finished" if complete else layout.INFRASTRUCTURE_MISSING
    with open(log, "a") as stream:
        stream.write(f"== {now()}: {verdict}\n{text}")


def compile_command(directory: Path, timeout: int, *targets: str) -> list[str]:
    """make with eval/Makefile in DIRECTORY, a working copy of the harness,
    for TARGETS, each compilation supervised with TIMEOUT seconds."""
    return [
        "make", "--no-print-directory", "-C", str(directory), "-f", str(EVAL / "Makefile"),
        f"COMPILE_TIMEOUT={timeout}", f"COMPILE_SUPERVISOR={TOOLS / 'rocq-compile-supervisor.sh'}",
        *targets,
    ]


def run_is_complete(prover: str, log: Path, output: Path) -> bool:
    """Whether a finished prover run produced a result, by the rule the grids
    apply to each run: its log shows no crash or infrastructure error once
    htimeout's kills and Vampire's recovered strategy aborts are set aside
    (log_has_crash_or_error_ignoring_backstop_kills), and its output is
    complete (atp_output_is_complete: one terminal status line, or empty for
    a prover under the htimeout backstop)."""
    script = (
        '. "$1" && ! log_has_crash_or_error_ignoring_backstop_kills "$2" '
        '&& atp_output_is_complete "$3" "$4"'
    )
    result = subprocess.run(["bash", "-c", script, "_", str(GRID_LIB), str(log), prover, str(output)])
    return result.returncode == 0


@dataclass
class Job:
    arm: str
    ties: list[str]
    round: int
    cell: str
    prover: str
    goal: str
    sha: str
    position: int


def main(argv: list[str]) -> int:
    try:
        config = parse_args(argv)
    except (LayoutError, OSError) as error:
        print(f"run-paired-eval.sh: {layout.describe(error)}", file=sys.stderr)
        return 2
    created = False
    try:
        _, created = lock_directory(config.out)
        processes = Processes()
        signal.signal(signal.SIGINT, processes.stop)
        signal.signal(signal.SIGTERM, processes.stop)
        run = Run(config, processes)
    except (LayoutError, OSError) as error:
        print(f"run-paired-eval.sh: {layout.describe(error)}", file=sys.stderr)
        if created:
            release_new_directory(config.out)
        return 2
    stop = None
    try:
        run.generate()
        if not config.only_generate:
            run.rounds()
            run.replays()
    except Interrupted:
        stop = "interrupted"
    except (LayoutError, OSError) as error:
        print(f"run-paired-eval.sh: {layout.describe(error)}", file=sys.stderr)
        stop = "error"
    try:
        return run.verdict(stop)
    except (LayoutError, OSError) as error:
        print(f"run-paired-eval.sh: {layout.describe(error)}", file=sys.stderr)
        print(f"paired run incomplete: {config.out}: its results cannot be read", flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
