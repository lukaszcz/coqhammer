"""The result tree of the paired runner (run-paired-eval.sh): its layout, the
arms, the run manifest, the two tables and what makes a cell finished, for the
runner and for the tools that read its results.

DIR/manifest.json        the settings of the run, its number of rounds and its
                         arms, in arm order
DIR/list.txt             a copy of the --list file
DIR/runs.tsv             one row per prover run or tied cell (RUNS_COLUMNS)
DIR/run.lock             held by the invocation of the runner working on DIR,
                         and shared by a reader (reading)
DIR/<arm>/problems/<cell>/<goal>.{p,prov,meta}
DIR/<arm>/problems.tsv   one row per problem file (PROBLEMS_COLUMNS)
DIR/<arm>/generation.tsv one row per goal of the list and cell: whether the
                         generation wrote its problem, and why not
                         (GENERATION_COLUMNS)
DIR/<arm>/generation.log the commands of the generation and their output
DIR/<arm>/sources.tsv    one row per hooked source file (SOURCES_COLUMNS);
                         absent for an external arm
DIR/<arm>/work/          the arm's eval working copy: problems/ (the hooked
                         sources) and logs/atp/<file>.log, what the
                         compilation of each source file printed; absent for
                         an external arm
DIR/<arm>/based-on       an external arm only: the arm whose sources replay it
DIR/<arm>/round<r>/atp/o/<prover>-<cell>/<goal>.p
                         the filtered prover output, where the hook's reconstr
                         mode reads it
DIR/<arm>/round<r>/logs/<prover>-<cell>/<goal>.log
                         what each run of the cell printed, for a run that
                         printed anything or did not finish
DIR/replays.tsv          one row per compilation of a source file in reconstr
                         mode (REPLAYS_COLUMNS)
DIR/<arm>/round<r>/out/<prover>-<cell>/<goal>.out
                         the hook's result of the replay of that output
DIR/<arm>/round<r>/logs/reconstr/<file>.log
                         what each compilation of the file printed (<file>
                         without its .v)
"""

from __future__ import annotations

import contextlib
import fcntl
import glob
import hashlib
import json
import os
import re
import shlex
import subprocess
from dataclasses import asdict, dataclass, fields as dataclass_fields
from pathlib import Path

import hook_calls
from szs_status import REPLAY_STATUSES
from tptp_stats import problem_stats

MANIFEST = "manifest.json"
LIST_COPY = "list.txt"
RUNS = "runs.tsv"
REPLAYS = "replays.tsv"
LOCK = "run.lock"
PROBLEMS = "problems.tsv"
GENERATION = "generation.tsv"
SOURCES = "sources.tsv"
BASED_ON = "based-on"
# The entries of DIR that are not arms, and so are no arm's name.
RUN_FILES = frozenset((MANIFEST, LIST_COPY, RUNS, REPLAYS, LOCK))
EVAL_DIR = Path(__file__).resolve().parents[1]
# The cells and budgets of the paired evaluation, in shell syntax.
CELLS_ENV = EVAL_DIR / "frozen" / "cells.env"
# The files of eval/ that determine what a row of a result directory means:
# what the runner runs, imports or sources to prepare and reduce the
# corpus, compile it, run and judge a prover, measure a time and replay an
# output, and the layout that judges a cell or a compilation finished.  An
# edit of one can change a problem, an output, a status, a verdict of
# completeness or a measured time, so a result directory is bound to their
# digest (harness_identity).  The corpora are not among them: the hooked
# sources an arm was prepared from are bound by its sources.tsv.
HARNESS_FILES = (
    "run-paired-eval.sh", "tools/paired_eval.py", "tools/paired_layout.py",
    "tools/szs_status.py", "tools/tptp_stats.py", "tools/hook_calls.py",
    "prepare-corpus.sh", "tools/insert-committed-preamble.py", "tools/mkhooks.sh",
    "tools/rmcomments.sh", "tools/rmcomments.c", "tools/coqnames.ml", "tools/utils.ml",
    "tools/keep-hooks.py", "Makefile", "tools/rocq-compile-supervisor.sh", "tools/measure-cpu.py",
    "atp/Makefile", "grid-checkpoint-lib.sh",
)
CELLS_ENV_NAMES = ("CELLS", "PROVERS", "PROVERS_LIGHT", "ATP_TIME", "ROUNDS")
# The file of an opam switch, under its prefix, that names its installed
# packages.  The problems of an arm are generated against the Rocq libraries
# installed there, so a result directory is bound to the versions of the
# packages whose name begins with one of LIBRARY_PREFIXES (libraries_digest).
SWITCH_STATE = Path(".opam-switch") / "switch-state"
LIBRARY_PREFIXES = ("rocq-", "coq-")
# How many of the offending files, rows, cells and compilations a message
# names.
NAMED_CELLS = 5

# The provers of eval/atp/Makefile, by target name, with the binaries a run of
# each needs on PATH.
PROVER_BINARIES = {
    "eprover": ("eprover",),
    "vampire": ("htimeout", "vampire"),
    "z3": ("htimeout", "z3_tptp"),
    "cvc4": ("htimeout", "cvc4"),
}
# The cells the hook knows, in the form COQHAMMER_HOOK_CELLS takes.
HOOK_CELLS = tuple(
    f"{selector}-{count}"
    for selector in ("knn", "nbayes")
    for count in (32, 64, 128, 256, 1024)
)
MODES = ("plain", "intros")

PROBLEMS_COLUMNS = (
    "goal", "cell", "sha256", "prov_sha256", "meta_sha256", "bytes", "formulas",
    "lifted_symbols", "symbols_by_arity",
)
# The companions of a problem <goal>.p, by the column of problems.tsv that
# holds the sha256 of each: the provenance sidecar and the selection
# metadata.
COMPANIONS = (("prov_sha256", ".prov"), ("meta_sha256", ".meta"))
RUNS_COLUMNS = (
    "arm", "round", "cell", "prover", "goal", "problem_sha256", "prov_sha256",
    "output_sha256", "status", "cpu_seconds", "kind", "source_arm", "invocation",
)
# The key of a cell of a round: a row of runs.tsv is its record.
RUN_KEY = ("arm", "round", "cell", "prover", "goal")
# The value of prov_sha256 and meta_sha256 for a problem without that
# companion, and of output_sha256 and cpu_seconds in a row without a run.
ABSENT = "absent"
NONE = "-"
INFRASTRUCTURE_MISSING = "infrastructure-missing"
# The status of an output without a status line.
NO_STATUS = "none"
SOURCES_COLUMNS = ("file", "sha256", "goals")
REPLAYS_COLUMNS = (
    "arm", "round", "file", "inputs_sha256", "outputs_sha256", "status",
    "cpu_seconds", "wall_seconds", "replays", "no_result",
    "unreplayed_contradictory", "invocation",
)
# The key of the compilation of a source file in a round: a row of
# replays.tsv is its record.
REPLAY_KEY = ("arm", "round", "file")
# The status of a replay row whose compilation ended normally with every
# replay accounted for (count_replays); any other is infrastructure-missing.
COMPILED = "compiled"
CONTRADICTORY_AXIOMS = "ContradictoryAxioms"
# The first word of a result the hook writes: the output was reconstructed,
# or every tactic failed on it.
SUCCESS = "Success"
FAILURE = "Failure"
# The line the hook prints at the start of each replay, in the child process
# of the attempt, before it reads the output: hook_reconstr in
# src/plugin/hammer_main.ml, "Reconstructing theorem <goal>
# (<prover>-<cell>)...".  The hook of a legacy plugin prints the same line.
ATTEMPT_RE = re.compile(
    rf"Reconstructing theorem (\S+) \(({'|'.join(PROVER_BINARIES)})-(\S+)\)\.\.\."
)
# The line the hook prints for a goal before its action in every mode, its
# attempts in reconstr mode and its problems in gen-atp mode
# (hammer_hook_tac), "Processing theorem <goal>...".
GOAL_LINE = "Processing theorem "
# The beginnings of the notice the hook prints when its action raises: in
# reconstr mode the child of an attempt, just before it exits without
# writing a result; in gen-atp mode the hook, which writes no problem of the
# goal for the cell it was at and for the cells after it.  They are the
# messages try_bind_fun (src/lib/hammer_errors.ml) gives a HammerError, a
# HammerFailure and an exception other than a Rocq user error.  The notices
# of a HammerTacticError and of a Rocq user error are their bare message,
# which cannot be told apart from other output.
ERROR_NOTICES = ("Hammer error: ", "Hammer failed: ", "CoqHammer bug: please report: ")
# The other lines of the hook in gen-atp mode that say what it did with a
# goal: "Parameters: <cell>" before the problem of each cell, in the order of
# the cells (hook_gen_atp), the line for a goal that is not a proposition,
# which has no problem (hammer_hook_tac), and the beginning of the warning
# for a file it could not read or write, in place of its action
# (hook_warn_on_sys_error).  A legacy plugin prints the same lines, for its
# ten cells.
CELL_LINE = "Parameters: "
NOT_A_PROPOSITION_LINE = "Goal not a proposition."
SYS_ERROR_NOTICE = "Warning: "
GENERATION_NOTICES = (*ERROR_NOTICES, SYS_ERROR_NOTICE)
# The notices of a generation that say that the infrastructure failed, not
# the translation of the goal: premise selection could not run (predict
# failed or was not found, Features.run_predict, or gave no advice) or the
# hook could not read or write a file.  None depends on the goal or on the
# arm's options, so a generation that prints one did not generate the arm,
# and is done again.  Every other notice is the translation's.
INFRASTRUCTURE_NOTICES = (
    "Hammer error: Dependency prediction failed.",
    "Hammer error: Predictor did not return advice.",
    SYS_ERROR_NOTICE,
)
# The length of a notice that generation.tsv keeps: its first line, cut.
NOTICE_LENGTH = 200

GENERATION_COLUMNS = ("goal", "cell", "reason", "notice")
# The reasons of generation.tsv (generation_rows): the problem is there; the
# goal is not a proposition; the hook printed a notice of the translation
# for the cell, or of the infrastructure (INFRASTRUCTURE_NOTICES); it did
# not reach the cell, stopped by the notice of an earlier one; nothing in
# the log explains the missing problem; a legacy log without the goal's
# line, which cannot say; an external arm, which has no generation.
PROBLEM = "problem"
NOT_A_PROPOSITION = "not-a-proposition"
TRANSLATION_ERROR = "error"
INFRASTRUCTURE = "infrastructure"
NOT_ATTEMPTED = "not-attempted"
UNEXPLAINED = "unexplained"
UNKNOWN = "unknown"
REASONS = (PROBLEM, NOT_A_PROPOSITION, TRANSLATION_ERROR, INFRASTRUCTURE, NOT_ATTEMPTED, UNEXPLAINED,
           UNKNOWN, ABSENT)
# The reasons that fail a generation: the arm is not generated, and the next
# command generates it again.
FAILED_GENERATION = (INFRASTRUCTURE, UNEXPLAINED)

ARM_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._+-]*")


class LayoutError(Exception):
    """A malformed input or result tree; the message says what and where."""


def describe(error: Exception) -> str:
    """The one line that reports ERROR, a LayoutError or an OSError."""
    if isinstance(error, OSError) and error.filename is not None:
        return f"{error.filename}: {error.strerror}"
    return str(error)


def read_text(path: Path) -> str:
    """The text of the file PATH, which must be UTF-8; LayoutError, naming
    the file, for one that cannot be read."""
    try:
        return path.read_text()
    except OSError as error:
        raise LayoutError(f"{path}: {error.strerror}") from None
    except UnicodeDecodeError as error:
        raise LayoutError(f"{path}: not UTF-8 ({error.reason} at byte {error.start})") from None


def load_cells_env(path: Path) -> dict[str, str]:
    """The values of CELLS_ENV_NAMES in the cells file PATH, sourced by
    bash."""
    script = '. "$1" && printf "%s\\n" ' + " ".join(f'"${name}"' for name in CELLS_ENV_NAMES)
    result = subprocess.run(
        ["bash", "-c", script, "_", str(path)], capture_output=True, text=True,
    )
    values = result.stdout.split("\n")[:len(CELLS_ENV_NAMES)]
    if result.returncode != 0 or len(values) != len(CELLS_ENV_NAMES) or not all(values):
        raise LayoutError(f"cannot read {' '.join(CELLS_ENV_NAMES)} from {path}: {result.stderr.strip()}")
    return dict(zip(CELLS_ENV_NAMES, values))


@dataclass(frozen=True)
class Arm:
    """An arm: generated from the list with a preamble, by the workspace
    plugin or by the plugin of an install prefix, or external, with problems
    made elsewhere."""

    name: str
    preamble: str = ""
    prefix: str = ""
    legacy: bool = False
    source: str = ""
    based_on: str = ""

    @property
    def external(self) -> bool:
        return bool(self.source)

    def definition(self) -> dict:
        return asdict(self)


def check_arm_name(name: str, where: str) -> None:
    if not ARM_NAME_RE.fullmatch(name):
        raise LayoutError(
            f"{where}: bad arm name {name!r}: letters, digits and ._+- only, "
            "beginning with a letter or a digit"
        )
    if name in RUN_FILES:
        raise LayoutError(
            f"{where}: bad arm name {name!r}: the runner's own files are named "
            f"{' '.join(sorted(RUN_FILES))}"
        )


def parse_arms_tsv(path: Path) -> list[Arm]:
    """The arms of an ARMS.tsv: one per line, name, preamble, prefix and flag
    separated by TABs, the last three possibly empty; blank lines and lines
    beginning with # are skipped.  The preamble is taken without its leading
    and trailing blanks, so that "Set Hammer X. " and "Set Hammer X." are one
    arm."""
    arms = []
    for number, line in enumerate(read_text(path).splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        where = f"{path}:{number}"
        fields = line.split("\t")
        if len(fields) != 4:
            raise LayoutError(
                f"{where}: expected 4 TAB-separated fields (name, preamble, "
                f"prefix, flag), found {len(fields)}"
            )
        name, preamble, prefix, flag = fields
        check_arm_name(name, where)
        if flag not in ("", "legacy"):
            raise LayoutError(f"{where}: unknown flag {flag!r} (empty or legacy)")
        if flag and not prefix:
            raise LayoutError(f"{where}: a legacy arm needs an install prefix")
        arms.append(Arm(name, preamble.strip(), prefix, flag == "legacy"))
    if not arms:
        raise LayoutError(f"{path}: no arm")
    return arms


def read_based_on(source: Path) -> str:
    path = source / BASED_ON
    try:
        based_on = path.read_text().strip()
    except OSError as error:
        raise LayoutError(f"an external arm needs {path}: {error.strerror}") from None
    check_arm_name(based_on, str(path))
    return based_on


def parse_external_arm(spec: str) -> Arm:
    """An --external-arm NAME=DIR.  When DIR is gone, its based-on is not
    known, and the arm is empty in that field: the runner takes the arm from
    the manifest if its problems were copied, and refuses it otherwise."""
    name, sep, directory = spec.partition("=")
    if not sep or not directory:
        raise LayoutError(f"--external-arm {spec!r}: expected NAME=DIR")
    check_arm_name(name, "--external-arm")
    source = Path(directory).resolve()
    based_on = read_based_on(source) if source.is_dir() else ""
    return Arm(name, source=str(source), based_on=based_on)


def read_list(path: Path) -> tuple[list[str], list[str]]:
    """The preparation command of a goal list, as an argument vector, and its
    goals.  The first line is "# ./prepare-corpus.sh ARGS..."; other lines
    beginning with # are comments; every other non-blank line is a goal."""
    lines = read_text(path).splitlines()
    if not lines or not lines[0].startswith("#"):
        raise LayoutError(f"{path}: the first line is not the preparation command")
    command = shlex.split(lines[0][1:])
    if not command or command[0] != "./prepare-corpus.sh":
        raise LayoutError(
            f"{path}: the first line does not run ./prepare-corpus.sh: {lines[0]}"
        )
    goals = [line.strip() for line in lines[1:] if line.strip() and not line.startswith("#")]
    if not goals:
        raise LayoutError(f"{path}: no goal")
    if len(set(goals)) != len(goals):
        raise LayoutError(f"{path}: a goal is listed twice")
    return command, goals


# The digests sha256_file has computed, by absolute path, while
# hashing_each_file_once is in effect; None otherwise.
_digests: dict[str, str] | None = None


@contextlib.contextmanager
def hashing_each_file_once():
    """Within the block, sha256_file hashes each file once and gives its
    first digest again after: for a reader of a result directory that nothing
    writes meanwhile, such as a summarizer, which checks every stored output
    through completeness and row_is_finished, a tied cell's source and a
    replay's inputs more than once.  The runner, which writes the files it
    hashes, never uses it."""
    global _digests
    outer, _digests = _digests, {}
    try:
        yield
    finally:
        _digests = outer


def sha256_file(path: Path) -> str:
    key = os.path.abspath(path)
    if _digests is not None and key in _digests:
        return _digests[key]
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    if _digests is not None:
        _digests[key] = digest.hexdigest()
    return digest.hexdigest()


def arm_dir(out: Path, arm: str) -> Path:
    return out / arm


def work_dir(out: Path, arm: str) -> Path:
    return out / arm / "work"


def problems_dir(out: Path, arm: str, cell: str) -> Path:
    return out / arm / "problems" / cell


def problems_tsv(out: Path, arm: str) -> Path:
    return out / arm / PROBLEMS


def sources_tsv(out: Path, arm: str) -> Path:
    return out / arm / SOURCES


def generation_tsv(out: Path, arm: str) -> Path:
    return out / arm / GENERATION


def generation_log_path(out: Path, arm: str, file: str) -> Path:
    """What the compilation of the hooked source FILE (a path under
    work/problems/) printed in the generation of ARM, as eval/Makefile
    writes it."""
    return work_dir(out, arm) / "logs" / "atp" / f"{file.removesuffix('.v')}.log"


def round_dir(out: Path, arm: str, round_number: int) -> Path:
    return out / arm / f"round{round_number}"


def output_path(out: Path, arm: str, round_number: int, prover: str, cell: str, goal: str) -> Path:
    return round_dir(out, arm, round_number) / "atp" / "o" / f"{prover}-{cell}" / f"{goal}.p"


def run_log_path(out: Path, arm: str, round_number: int, prover: str, cell: str, goal: str) -> Path:
    return round_dir(out, arm, round_number) / "logs" / f"{prover}-{cell}" / f"{goal}.log"


def result_path(out: Path, arm: str, round_number: int, prover: str, cell: str, goal: str) -> Path:
    """The hook's result of the replay of an output, where reconstr mode
    writes it."""
    return round_dir(out, arm, round_number) / "out" / f"{prover}-{cell}" / f"{goal}.out"


def replay_log_path(out: Path, arm: str, round_number: int, file: str) -> Path:
    return round_dir(out, arm, round_number) / "logs" / "reconstr" / f"{file.removesuffix('.v')}.log"


def replay_work_dir(out: Path, arm: str, round_number: int) -> Path:
    """The working directory of the round's compilations in reconstr mode,
    while they run."""
    return round_dir(out, arm, round_number) / "replay-work"


def write_atomic(path: Path, data: bytes) -> None:
    tmp = path.with_name(f".{path.name}.tmp")
    with open(tmp, "wb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)


def tsv_line(columns: tuple[str, ...], row: dict) -> str:
    values = [str(row[column]) for column in columns]
    for value in values:
        if "\t" in value or "\n" in value:
            raise LayoutError(f"a TSV value holds a TAB or a newline: {value!r}")
    return "\t".join(values) + "\n"


def write_tsv(path: Path, columns: tuple[str, ...], rows: list[dict]) -> None:
    text = "\t".join(columns) + "\n" + "".join(tsv_line(columns, row) for row in rows)
    write_atomic(path, text.encode())


def read_tsv(path: Path, columns: tuple[str, ...]) -> list[dict]:
    """The rows of a table written by write_tsv or appended by the runner.  A
    last line without its newline is the trace of an interrupted append and
    is not a row."""
    text = read_text(path)
    lines = text.split("\n")
    lines.pop()  # the empty string after the last newline, or a partial line
    if not lines or tuple(lines[0].split("\t")) != columns:
        raise LayoutError(f"{path}: the header is not {' '.join(columns)}")
    rows = []
    for number, line in enumerate(lines[1:], 2):
        fields = line.split("\t")
        if len(fields) != len(columns):
            raise LayoutError(f"{path}:{number}: {len(fields)} fields, expected {len(columns)}")
        rows.append(dict(zip(columns, fields)))
    return rows


def companion_hash(path: Path) -> str:
    """The sha256 of the companion file PATH of a problem, ABSENT when there
    is none."""
    return sha256_file(path) if path.is_file() else ABSENT


def problem_row(cell: str, path: Path) -> dict:
    """The row of problems.tsv of the problem file PATH of CELL, with the
    hashes of its companions (COMPANIONS)."""
    data = path.read_bytes()
    stats = problem_stats(data.decode("utf-8", "replace"))
    return {
        "goal": path.name.removesuffix(".p"), "cell": cell,
        "sha256": hashlib.sha256(data).hexdigest(),
        **{column: companion_hash(path.with_suffix(suffix)) for column, suffix in COMPANIONS},
        "bytes": len(data), "formulas": stats.formulas,
        "lifted_symbols": stats.lifted_symbols,
        "symbols_by_arity": stats.symbols_by_arity_text(),
    }


def read_problems(out: Path, arm: str) -> list[dict]:
    return read_tsv(problems_tsv(out, arm), PROBLEMS_COLUMNS)


def run_key(row: dict) -> tuple:
    """The RUN_KEY of a row, with the round as a number."""
    return tuple(int(row[column]) if column == "round" else row[column] for column in RUN_KEY)


def run_rows(out: Path) -> list[dict]:
    """The rows of runs.tsv, none before it exists."""
    path = out / RUNS
    return read_tsv(path, RUNS_COLUMNS) if path.exists() else []


def last_of(rows: list[dict]) -> dict[tuple, dict]:
    """The last of ROWS, rows of runs.tsv, for each cell of a round.  A cell
    is run again when it is not finished, so a later row replaces an earlier
    one."""
    return {run_key(row): row for row in rows}


def lines_of(rows: list[dict]) -> dict[tuple, int]:
    """The line of runs.tsv that holds the last of ROWS, all its rows, for
    each cell of a round, the header being line 1.  Every run of a cell and
    every tie appends a row, so the line names the run whose output the cell
    holds."""
    return {run_key(row): number for number, row in enumerate(rows, 2)}


def last_runs(out: Path) -> dict[tuple, dict]:
    return last_of(run_rows(out))


def run_lines(out: Path) -> dict[tuple, int]:
    return lines_of(run_rows(out))


def stored_output(out: Path, row: dict) -> Path:
    return output_path(out, row["arm"], int(row["round"]), row["prover"], row["cell"], row["goal"])


def row_is_finished(out: Path, row: dict, last: dict[tuple, dict]) -> bool:
    """Whether ROW, the last row of its cell, records a finished cell; LAST is
    last_runs(OUT).  runs.tsv says what was done, and the disk confirms that
    it is still there: the row has a status other than infrastructure-missing
    and its stored output is on disk with the hash it records.  A tied row
    also needs its source: the last row of source_arm for the same round,
    cell, prover and goal is a finished run of the same problem with the same
    output, so that a tied row never outlives the run it copied."""
    if row["status"] == INFRASTRUCTURE_MISSING:
        return False
    path = stored_output(out, row)
    if not path.is_file() or sha256_file(path) != row["output_sha256"]:
        return False
    if row["kind"] == "run":
        return True
    source = last.get(run_key(dict(row, arm=row["source_arm"])))
    return (
        source is not None and source["kind"] == "run"
        and source["problem_sha256"] == row["problem_sha256"]
        and source["output_sha256"] == row["output_sha256"]
        and row_is_finished(out, source, last)
    )


def harness_identity() -> dict[str, str]:
    """The sha256 of each of HARNESS_FILES, by its path under eval/, or
    "missing"."""
    return {name: sha256_file(EVAL_DIR / name) if (EVAL_DIR / name).is_file() else "missing"
            for name in HARNESS_FILES}


def harness_digest(identity: dict[str, str]) -> str:
    """One sha256 over a harness_identity: of one line per file, in the
    byte order of the paths, "<path> TAB <sha256> LF"."""
    text = "".join(f"{name}\t{identity[name]}\n" for name in sorted(identity))
    return hashlib.sha256(text.encode()).hexdigest()


def harness_differences(recorded: dict[str, str], current: dict[str, str]) -> list[str]:
    """The files of two harness_identity records whose hashes differ, or
    that one of them lacks, sorted."""
    return sorted(name for name in recorded.keys() | current.keys()
                  if recorded.get(name) != current.get(name))


def invocation_of(row: dict) -> int:
    """The index in the manifest's invocations of the invocation that wrote
    ROW, a row of runs.tsv or replays.tsv."""
    return int(row["invocation"])


def run_invocation(row: dict, last: dict[tuple, dict]) -> int:
    """The invocation that ran the prover run whose answer ROW, the last row
    of a cell, holds: the one that wrote it for a run, and for a tied row
    the one that wrote the last row of its source; LAST is last_runs(OUT)."""
    if row["kind"] == "run":
        return invocation_of(row)
    return invocation_of(last[run_key(dict(row, arm=row["source_arm"]))])


def same_invocation(first: dict, second: dict, last: dict[tuple, dict]) -> bool:
    """Whether the prover runs of two last rows, such as those of two arms
    for one round, cell, prover and goal, were run by one invocation: the
    rotation of the arms and the side-by-side start of their runs hold
    within an invocation only, so runs of two invocations were not made
    under one load."""
    return run_invocation(first, last) == run_invocation(second, last)


def switch_prefix(rocq: str | None) -> Path | None:
    """The prefix of the opam switch of the rocq executable ROCQ, a path as
    PATH finds it, its symbolic links not followed: the directory above its
    bin; None when ROCQ is None."""
    return None if rocq is None else Path(rocq).parent.parent


def installed_packages(prefix: Path | None) -> dict[str, str] | None:
    """The packages installed in the opam switch at PREFIX, version by
    name: the strings "<name>.<version>" of the field installed of its
    SWITCH_STATE, a file of the opam format, in which a package name has no
    dot.  None when PREFIX is None or the file is absent, cannot be read or
    has no such field."""
    if prefix is None:
        return None
    try:
        text = (prefix / SWITCH_STATE).read_text()
    except (OSError, UnicodeDecodeError):
        return None
    field = re.search(r'^installed:\s*(\[[^\]]*\]|"[^"]*")', text, re.M)
    if field is None:
        return None
    entries = re.findall(r'"([^"]*)"', field.group(1))
    if not all("." in entry for entry in entries):
        return None
    return dict(entry.split(".", 1) for entry in entries)


def library_packages(packages: dict[str, str] | None) -> dict[str, str]:
    """The packages of PACKAGES (installed_packages) that are Rocq libraries
    or Rocq itself, those whose name begins with one of LIBRARY_PREFIXES;
    none for None."""
    return {name: version for name, version in (packages or {}).items()
            if name.startswith(LIBRARY_PREFIXES)}


def libraries_digest(packages: dict[str, str] | None) -> str | None:
    """One sha256 over the library_packages of PACKAGES: of one line
    "<name>.<version> LF" per package, the lines sorted in byte order; None
    when PACKAGES is None."""
    if packages is None:
        return None
    lines = sorted(f"{name}.{version}\n" for name, version in library_packages(packages).items())
    return hashlib.sha256("".join(lines).encode()).hexdigest()


def library_differences(recorded: dict[str, str] | None, current: dict[str, str] | None) -> list[str]:
    """The library_packages that differ between two installed_packages
    records, sorted by name: "added <name> <version>" for one that only
    CURRENT has, "removed <name> <version>" for one that only RECORDED has,
    and "<name> <recorded version> -> <current version>"."""
    before, after = library_packages(recorded), library_packages(current)
    found = []
    for name in sorted(before.keys() | after.keys()):
        if name not in before:
            found.append(f"added {name} {after[name]}")
        elif name not in after:
            found.append(f"removed {name} {before[name]}")
        elif before[name] != after[name]:
            found.append(f"{name} {before[name]} -> {after[name]}")
    return found


# The fields of a manifest that its readers use, with their types: of the
# manifest, of its settings, of its list, of an invocation, of an arm's
# entry, of every finished generation, of that of an arm generated by a
# plugin, of the plugin's record, and of the copy of an external arm.
NUMBER = (int, float)
MANIFEST_FIELDS = {
    "settings": dict, "rounds": int, "list": dict, "arms": list, "invocations": list, "harness": dict,
    "packages": (dict, type(None)),
}
SETTINGS_FIELDS = {
    "list_sha256": str, "cells_env_sha256": str, "cells": list, "provers": list,
    "atp_time": int, "mode": str, "binaries": dict, "harness_sha256": str, "jobs": int,
    "libraries_sha256": (str, type(None)),
}
LIST_FIELDS = {"path": str, "tracked_unmodified": bool}
INVOCATION_FIELDS = {"argv": list, "commit": str, "started": str, "worktree_modified": bool, "jobs": int}
ENTRY_FIELDS = {"definition": dict, "generation": (dict, type(None))}
GENERATION_FIELDS = {"commit": str, "worktree_modified": bool}
GENERATED_FIELDS = {"wall_seconds": NUMBER, "cpu_seconds": NUMBER, "plugin": dict}
PLUGIN_FIELDS = {"digest": str, "rocq_version": str}
EXTERNAL_FIELDS = {"source_digest": str, "wall_seconds": type(None), "cpu_seconds": type(None)}


def missing_field(record: dict, wanted: dict, where: str) -> str | None:
    """The first field of WANTED that RECORD lacks or holds with another
    type, as WHERE.<field>; None when it has them all."""
    for name, kind in wanted.items():
        if name not in record:
            return f"no {where}{name}"
        if not isinstance(record[name], kind):
            return f"{where}{name} is {json.dumps(record[name])}"
    return None


def manifest_defect(manifest) -> str | None:
    """What makes MANIFEST unusable by its readers: a field they use that
    is missing or of another type, an arm definition with other fields than
    Arm's, or no round; None for a usable one."""
    if not isinstance(manifest, dict):
        return "not a JSON object"
    defect = (missing_field(manifest, MANIFEST_FIELDS, "")
              or missing_field(manifest["settings"], SETTINGS_FIELDS, "settings.")
              or missing_field(manifest["list"], LIST_FIELDS, "list."))
    if defect:
        return defect
    if manifest["rounds"] < 1:
        return f"rounds is {manifest['rounds']}"
    for number, invocation in enumerate(manifest["invocations"]):
        if not isinstance(invocation, dict):
            return f"invocations[{number}] is not a JSON object"
        defect = missing_field(invocation, INVOCATION_FIELDS, f"invocations[{number}].")
        if defect:
            return defect
    names = {field.name for field in dataclass_fields(Arm)}
    for number, entry in enumerate(manifest["arms"]):
        where = f"arms[{number}]."
        if not isinstance(entry, dict):
            return f"{where[:-1]} is not a JSON object"
        defect = missing_field(entry, ENTRY_FIELDS, where)
        if defect:
            return defect
        if set(entry["definition"]) != names:
            return f"{where}definition has the fields {' '.join(sorted(entry['definition']))}"
        generation = entry["generation"]
        if generation is not None:
            where += "generation."
            defect = missing_field(generation, GENERATION_FIELDS, where) or (
                missing_field(generation, EXTERNAL_FIELDS, where) if entry["definition"]["source"]
                else missing_field(generation, GENERATED_FIELDS, where)
                or missing_field(generation["plugin"], PLUGIN_FIELDS, f"{where}plugin."))
            if defect:
                return defect
    return None


def read_manifest(out: Path) -> dict:
    """The manifest of OUT; LayoutError for one that cannot be read or is
    not usable (manifest_defect)."""
    path = out / MANIFEST
    if not path.exists():
        raise LayoutError(f"{out}: no {MANIFEST}: not a result directory of the paired runner")
    try:
        manifest = json.loads(read_text(path))
    except ValueError as error:
        raise LayoutError(f"{path}: not JSON: {error}") from None
    defect = manifest_defect(manifest)
    if defect:
        raise LayoutError(f"{path}: {defect}: not a manifest the paired runner wrote")
    return manifest


def write_manifest(out: Path, manifest: dict) -> None:
    write_atomic(out / MANIFEST, (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode())


def manifest_arms(manifest: dict) -> list[Arm]:
    """The arms of a manifest, in arm order."""
    return [Arm(**entry["definition"]) for entry in manifest["arms"]]


def manifest_rounds(manifest: dict) -> int:
    """The number of rounds of the run: the largest any command asked for."""
    return manifest["rounds"]


def generated_arms(manifest: dict) -> list[str]:
    """The arms of a manifest whose generation finished, in arm order: the
    arms that are bound to their definition and have problems."""
    return [entry["definition"]["name"] for entry in manifest["arms"] if entry["generation"] is not None]


def key_text(key: tuple) -> str:
    """A RUN_KEY or a REPLAY_KEY, as a message names it."""
    return " ".join((key[0], f"round {key[1]}", *key[2:]))


def named(items: list[str]) -> str:
    """The first NAMED_CELLS of ITEMS, as a message names them."""
    return ", ".join(items[:NAMED_CELLS]) + (", ..." if len(items) > NAMED_CELLS else "")


def problem_mismatches(out: Path, arm: str) -> list[str]:
    """The problem files of ARM that are missing or differ from their row in
    its problems.tsv, their companions included (a companion recorded absent
    must be absent)."""
    found = []
    for row in read_problems(out, arm):
        problem = problems_dir(out, arm, row["cell"]) / f"{row['goal']}.p"
        if not problem.is_file() or sha256_file(problem) != row["sha256"]:
            found.append(str(problem))
        for column, suffix in COMPANIONS:
            companion = problem.with_suffix(suffix)
            if row[column] == ABSENT:
                if companion.exists():
                    found.append(str(companion))
            elif not companion.is_file() or sha256_file(companion) != row[column]:
                found.append(str(companion))
    return found


def expected_problems(out: Path, manifest: dict) -> list[tuple[tuple, dict]]:
    """The cells the run is expected to hold, each with the row of
    problems.tsv of its problem: for every generated arm, every problem of
    its problems.tsv, every round of the run and every prover of its
    settings.  An arm without a finished generation has none; a goal of the
    list without a problem in an arm has none in it."""
    rounds = range(1, manifest_rounds(manifest) + 1)
    provers = manifest["settings"]["provers"]
    return [
        ((arm, round_number, row["cell"], prover, row["goal"]), row)
        for arm in generated_arms(manifest)
        for row in read_problems(out, arm)
        for round_number in rounds
        for prover in provers
    ]


def expected_cells(out: Path, manifest: dict) -> list[tuple]:
    """The keys (RUN_KEY) of the cells the run is expected to hold
    (expected_problems)."""
    return [key for key, _ in expected_problems(out, manifest)]


def replay_source(arm: Arm) -> str:
    """The arm whose hooked sources replay ARM: the arm an external arm is
    based on, and every other arm itself."""
    return arm.based_on or arm.name


def source_rows(work: Path) -> list[dict]:
    """The rows of sources.tsv for the eval working copy WORK: one per source
    file of problems/**/*.v with a hook, by its path under problems/, in the
    byte order of the paths, with its sha256 and the names of its hooks in
    the order of the file, separated by single blanks.  The hooks are those
    keep-hooks.py reads; after its reduction a name is a goal of the list,
    which has no blank, and the goal of its only hook."""
    files = sorted(glob.glob("problems/**/*.v", recursive=True, root_dir=work))
    try:
        hooks = hook_calls.read_hooks([str(work / file) for file in files])
    except hook_calls.HookError as error:
        raise LayoutError(f"{work}: {error}") from None
    goals: dict[str, list[str]] = {}
    for path, match in hooks:
        name = hook_calls.name_of(match)
        if not name or re.search(r"\s", name):
            raise LayoutError(f"{path}: a hook named {name!r}: a goal name is not empty and has no blank")
        goals.setdefault(path, []).append(name)
    return [
        {"file": file.removeprefix("problems/"), "sha256": sha256_file(work / file),
         "goals": " ".join(goals[str(work / file)])}
        for file in files if str(work / file) in goals
    ]


def read_sources(out: Path, arm: str) -> list[dict]:
    return read_tsv(sources_tsv(out, arm), SOURCES_COLUMNS)


def source_goals(out: Path, arm: str) -> dict[str, list[str]]:
    """The hooked source files of ARM's working copy as its sources.tsv
    records them, by their path under work/problems/, each with its goals in
    the order of the file."""
    return {row["file"]: row["goals"].split(" ") for row in read_sources(out, arm)}


def source_mismatches(out: Path, arm: str) -> list[str]:
    """The source files of ARM's sources.tsv that are missing or differ from
    their row."""
    problems = work_dir(out, arm) / "problems"
    return [
        str(problems / row["file"]) for row in read_sources(out, arm)
        if not (problems / row["file"]).is_file() or sha256_file(problems / row["file"]) != row["sha256"]
    ]


def inconsistency(out: Path, manifest: dict, tables: Tables) -> str | None:
    """Why the results of the result directory OUT do not stand for its
    problems and sources, in one line naming the first offenders; None when
    they do.  TABLES is read_tables(OUT).  The problem files and their
    companions of every generated arm must be those of its problems.tsv
    (problem_mismatches), its generation.tsv must agree with its
    problems.tsv (generation_mismatches), and the hooked sources of every
    generated arm but an external one must be those of its sources.tsv
    (source_mismatches), a table that is missing being an offender itself;
    the last row of every expected cell that has one must record the
    problem_sha256 of its problem in problems.tsv; every last row must name
    an invocation of the manifest; and the results of every compilation
    whose last row is compiled and records them as they are must name the
    goal and the output of their path (result_mismatches): a result changed
    since only makes its compilation unfinished."""
    external = {arm.name for arm in manifest_arms(manifest) if arm.external}
    files = []
    for name in generated_arms(manifest):
        checks = [(problems_tsv(out, name), problem_mismatches),
                  (generation_tsv(out, name), generation_mismatches)]
        if name not in external:
            checks.append((sources_tsv(out, name), source_mismatches))
        for table, mismatches in checks:
            files += mismatches(out, name) if table.is_file() else [str(table)]
    if files:
        return (f"{len(files)} problem or source files of {out} are missing or differ from their "
                f"problems.tsv, generation.tsv or sources.tsv, so its results do not stand for them: "
                f"{named(files)}")
    last = tables.last
    rows = [key_text(key) for key, problem in expected_problems(out, manifest)
            if key in last and last[key]["problem_sha256"] != problem["sha256"]]
    if rows:
        return (f"{len(rows)} cells of {out} have a last row in {RUNS} whose problem_sha256 is not the "
                f"sha256 of their problem in problems.tsv, so their results do not stand for the "
                f"problems: {named(rows)}")
    count = len(manifest["invocations"])
    rows = [key_text(key) for key, row in [*last.items(), *tables.replays.items()]
            if not (row["invocation"].isdigit() and invocation_of(row) < count)]
    if rows:
        return (f"{len(rows)} last rows of {RUNS} or {REPLAYS} of {out} name no invocation of its "
                f"{MANIFEST}: {named(rows)}")
    results = []
    for replay in expected_replays(out, manifest):
        row = tables.replays.get(replay.key)
        if row and row["status"] == COMPILED and row["outputs_sha256"] == replay_outputs_digest(out, replay):
            results += result_mismatches(out, replay)
    if results:
        return (f"{len(results)} results of {out} do not name the goal and the output of their path: "
                f"{named(results)}")
    return None


def goal_files(out: Path, arm: str) -> dict[str, str]:
    """The source file of each goal of ARM's sources.tsv.  A goal hooked in
    two files would be replayed by two compilations, and is an error."""
    files: dict[str, str] = {}
    for file, goals in source_goals(out, arm).items():
        for goal in goals:
            if goal in files:
                raise LayoutError(
                    f"{sources_tsv(out, arm)}: goal {goal} is hooked in {files[goal]} and in {file}")
            files[goal] = file
    return files


def unhooked_goals(out: Path, arm: str, source: str) -> list[str]:
    """The goals of ARM's problems without a hook in the sources of the arm
    SOURCE, sorted: no compilation would replay their outputs."""
    hooked = goal_files(out, source)
    return sorted({row["goal"] for row in read_problems(out, arm)} - hooked.keys())


@dataclass
class GoalLog:
    """What the hook printed for a goal in gen-atp mode (goal_logs): the
    cells it began, in order, each with the first line of the first notice
    it printed for it (GENERATION_NOTICES) or None; the notice it printed
    before it began a cell, or None; and whether the goal is not a
    proposition."""

    cells: dict[str, str | None]
    notice: str | None = None
    not_a_proposition: bool = False


def goal_logs(text: str) -> dict[str, GoalLog]:
    """The goals in TEXT, the output of a compilation in gen-atp mode, each
    with what the hook printed from its line (GOAL_LINE) to the next goal's
    line or the end: Rocq checks the goals of a file one after another, and
    the hook writes the problems of a goal cell after cell, each after its
    line (CELL_LINE), and stops at a notice."""
    goals: dict[str, GoalLog] = {}
    current: GoalLog | None = None
    cell = None
    for line in text.splitlines():
        if line.startswith(GOAL_LINE) and line.endswith("..."):
            current = goals.setdefault(line[len(GOAL_LINE):-len("...")], GoalLog({}))
            cell = None
        elif current is None:
            continue
        elif line.startswith(CELL_LINE):
            cell = line[len(CELL_LINE):].strip()
            current.cells.setdefault(cell, None)
        elif line.startswith(NOT_A_PROPOSITION_LINE):
            current.not_a_proposition = True
        elif line.startswith(GENERATION_NOTICES):
            notice = line[:NOTICE_LENGTH].replace("\t", " ")
            if cell is None:
                current.notice = current.notice or notice
            elif current.cells[cell] is None:
                current.cells[cell] = notice
    return goals


def notice_reason(notice: str) -> str:
    return INFRASTRUCTURE if notice.startswith(INFRASTRUCTURE_NOTICES) else TRANSLATION_ERROR


def generation_reason(log: GoalLog | None, cell: str, legacy: bool) -> tuple[str, str]:
    """The reason and the notice (or NONE) of a goal without a problem at
    CELL, from LOG, what the hook printed for the goal, None when it printed
    nothing; LEGACY for the log of a legacy plugin."""
    if log is None:
        return (UNKNOWN if legacy else UNEXPLAINED), NONE
    if log.not_a_proposition:
        return NOT_A_PROPOSITION, NONE
    notice = log.cells[cell] if cell in log.cells else log.notice
    if notice is not None:
        return notice_reason(notice), notice
    if cell not in log.cells:
        earlier = next((notice for notice in log.cells.values() if notice is not None), None)
        if earlier is not None:
            return NOT_ATTEMPTED, earlier
    return UNEXPLAINED, NONE


def generation_rows(goals: list[str], cells: list[str], present: set[tuple[str, str]],
                    logs: dict[str, GoalLog] | None, legacy: bool = False) -> list[dict]:
    """The rows of generation.tsv of an arm: for every goal of GOALS, the
    goals of the list and then those of PRESENT, the (cell, goal) of its
    problems, that the list does not name, and every cell of CELLS, the
    reason, PROBLEM when it has a problem; LOGS are the goal_logs of the
    compilations of the generation, None for an external arm, whose goals
    without a problem are ABSENT."""
    extra = sorted({goal for _, goal in present} - set(goals))
    rows = []
    for goal in [*goals, *extra]:
        for cell in cells:
            if (cell, goal) in present:
                reason, notice = PROBLEM, NONE
            elif logs is None:
                reason, notice = ABSENT, NONE
            else:
                reason, notice = generation_reason(logs.get(goal), cell, legacy)
            rows.append({"goal": goal, "cell": cell, "reason": reason, "notice": notice})
    return rows


def arm_goal_logs(out: Path, arm: str) -> dict[str, GoalLog]:
    """The goal_logs of the compilations of ARM's generation, one log per
    file of its sources.tsv; a file without a log has no goal in them."""
    logs: dict[str, GoalLog] = {}
    for file in source_goals(out, arm):
        path = generation_log_path(out, arm, file)
        if path.is_file():
            logs.update(goal_logs(path.read_text(errors="replace")))
    return logs


def read_generation(out: Path, arm: str) -> dict[tuple[str, str], dict]:
    """The rows of ARM's generation.tsv by (cell, goal): the reason, and the
    notice, why the goal has no problem at the cell in the arm, or PROBLEM."""
    return {(row["cell"], row["goal"]): row for row in read_tsv(generation_tsv(out, arm), GENERATION_COLUMNS)}


def generation_mismatches(out: Path, arm: str) -> list[str]:
    """What makes ARM's generation.tsv disagree with its problems.tsv: a
    (cell, goal) of a problem without the reason PROBLEM, one with that
    reason and no problem, and an unknown reason."""
    if not problems_tsv(out, arm).is_file():
        return []
    reasons = read_generation(out, arm)
    problems = {(row["cell"], row["goal"]) for row in read_problems(out, arm)}
    found = [f"{generation_tsv(out, arm)}: {cell} {goal}: {row['reason']}"
             for (cell, goal), row in reasons.items()
             if row["reason"] not in REASONS or (row["reason"] == PROBLEM) != ((cell, goal) in problems)]
    found += [f"{generation_tsv(out, arm)}: {cell} {goal}: no row"
              for cell, goal in sorted(problems - reasons.keys())]
    return found


def replayed_statuses(arm: Arm) -> tuple[str, ...]:
    """The statuses of the outputs the plugin of ARM, a generated arm,
    replays: a legacy plugin's hook replays an output that reports Theorem
    (it greps for "SZS status Theorem"), every other the REPLAY_STATUSES
    (Provers.read_status)."""
    return ("Theorem",) if arm.legacy else REPLAY_STATUSES


@dataclass(frozen=True)
class Replay:
    """The compilation of a hooked source file in reconstr mode for an arm
    and a round.  Its goals are those of the file in sources.tsv; its inputs
    are the keys (RUN_KEY) of the expected cells of the arm and round whose
    goal is one of them, whose stored outputs the compilation replays when
    their status is one of STATUSES, those the plugin replays."""

    arm: str
    round: int
    file: str
    goals: tuple[str, ...]
    inputs: tuple[tuple, ...]
    statuses: tuple[str, ...]

    @property
    def key(self) -> tuple:
        return (self.arm, self.round, self.file)


def replay_key(row: dict) -> tuple:
    """The REPLAY_KEY of a row, with the round as a number."""
    return (row["arm"], int(row["round"]), row["file"])


def expected_replays(out: Path, manifest: dict) -> list[Replay]:
    """The compilations the run is expected to hold: for every generated
    arm, every round of the run, and every source file of the sources.tsv of
    the arm's replay_source with an input.  A file whose goals have no
    problem in the arm has nothing to replay and is not compiled; a problem
    whose goal has no file is an error."""
    by_file: dict[tuple, list[tuple]] = {}
    arms = {arm.name: arm for arm in manifest_arms(manifest)}
    files = {name: goal_files(out, replay_source(arms[name])) for name in generated_arms(manifest)}
    for key in expected_cells(out, manifest):
        file = files[key[0]].get(key[4])
        if file is None:
            raise LayoutError(f"arm {key[0]}: goal {key[4]} has no hook in the sources of "
                              f"arm {replay_source(arms[key[0]])}")
        by_file.setdefault((key[0], key[1], file), []).append(key)
    replays = []
    for name in generated_arms(manifest):
        source = arms[replay_source(arms[name])]
        for round_number in range(1, manifest_rounds(manifest) + 1):
            for file, goals in source_goals(out, source.name).items():
                inputs = by_file.get((name, round_number, file))
                if inputs:
                    replays.append(Replay(name, round_number, file, tuple(goals), tuple(inputs),
                                          replayed_statuses(source)))
    return replays


def last_replays(out: Path) -> dict[tuple, dict]:
    """The last row of replays.tsv for each compilation; as in runs.tsv, a
    later row replaces an earlier one."""
    path = out / REPLAYS
    if not path.exists():
        return {}
    return {replay_key(row): row for row in read_tsv(path, REPLAYS_COLUMNS)}


def replay_inputs_digest(replay: Replay, last: dict[tuple, dict], lines: dict[tuple, int]) -> str | None:
    """What a compilation read: the sha256 of one line per input, in the byte
    order of the keys, "<cell> TAB <prover> TAB <goal> TAB <line> TAB
    <output_sha256> LF", with the line of runs.tsv that holds the input's
    last row (run_lines) and its output hash.  A rerun or a new tie of an
    input changes its line, so the digest changes with it even when the new
    output has the same bytes.  None when an input has no row."""
    if any(key not in last for key in replay.inputs):
        return None
    text = "".join(
        f"{key[2]}\t{key[3]}\t{key[4]}\t{lines[key]}\t{last[key]['output_sha256']}\n"
        for key in sorted(replay.inputs)
    )
    return hashlib.sha256(text.encode()).hexdigest()


def replay_results(out: Path, replay: Replay) -> list[Path]:
    """The results (.out files) of the goals of the file in the arm's round,
    of every prover and cell: what the compilation wrote."""
    base = round_dir(out, replay.arm, replay.round) / "out"
    return sorted(path for goal in replay.goals for path in base.glob(f"*/{glob.escape(goal)}.out"))


def result_words(path: Path) -> tuple[str, str] | None:
    """The outcome and the tactic of the result file PATH,
    out/<prover>-<cell>/<goal>.out, that the hook wrote: "Success <goal>
    <prover>-<cell> <tactic>" or "Failure <goal> <prover>-<cell>".  None for
    a result of another form, or whose goal and <prover>-<cell> are not
    those of its path: the hook read an output it was not given, or the
    file was written by something else."""
    words = read_text(path).split(None, 3)
    if len(words) < 3 or words[0] not in (SUCCESS, FAILURE) or (words[1], words[2]) != (
            path.name.removesuffix(".out"), path.parent.name):
        return None
    return words[0], words[3].strip() if words[0] == SUCCESS and len(words) > 3 else ""


def parse_result(path: Path) -> tuple[str, str]:
    """result_words of PATH, for a reader of a result directory; LayoutError
    for a result that does not match its path."""
    words = result_words(path)
    if words is None:
        raise LayoutError(f"{path}: not a result of the goal and the output of its path")
    return words


def result_mismatches(out: Path, replay: Replay) -> list[str]:
    """The results of REPLAY (replay_results) that do not match their path
    (result_words)."""
    return [str(path) for path in replay_results(out, replay) if result_words(path) is None]


def replay_outputs_digest(out: Path, replay: Replay) -> str:
    """What a compilation wrote: the sha256 of one line per result of
    replay_results, in their byte order, "<prover>-<cell>/<goal>.out TAB
    <sha256> LF"; a result lost or added changes it."""
    base = round_dir(out, replay.arm, replay.round) / "out"
    text = "".join(f"{path.relative_to(base)}\t{sha256_file(path)}\n" for path in replay_results(out, replay))
    return hashlib.sha256(text.encode()).hexdigest()


def replay_is_finished(out: Path, row: dict, replay: Replay, last: dict[tuple, dict],
                       lines: dict[tuple, int]) -> bool:
    """Whether ROW, the last row of REPLAY, records a finished compilation;
    LAST and LINES are last_runs(OUT) and run_lines(OUT).  The row's
    compilation ended normally with every replay accounted for (status
    compiled, count_replays) and every input is a finished cell.  The two
    digests of the row are those of the inputs and of the results as they
    are now: a replay never outlives the outputs it read nor the results it
    wrote."""
    return (
        row["status"] == COMPILED
        and all(key in last and row_is_finished(out, last[key], last) for key in replay.inputs)
        and row["inputs_sha256"] == replay_inputs_digest(replay, last, lines)
        and row["outputs_sha256"] == replay_outputs_digest(out, replay)
    )


@dataclass(frozen=True)
class Attempt:
    """A replay the hook began, as the output of a compilation shows it:
    the cell, prover and goal of the output it read, and whether the hook's
    error notice (ERROR_NOTICES) is in the attempt's part of the output."""

    cell: str
    prover: str
    goal: str
    notice: bool


def replay_attempts(text: str) -> list[Attempt]:
    """The attempts in TEXT, the output of a compilation in reconstr mode, in
    order.  The part of the output of an attempt runs from its line
    (ATTEMPT_RE) to the next attempt line, goal line (GOAL_LINE) or the end:
    the hook runs the attempts of a goal one after another, each in a child
    process that it waits for, and Rocq checks the goals of a file one after
    another, so what is printed between two such lines comes from the child
    of the attempt or from the processes it starts."""
    attempts: list[Attempt] = []
    current: list | None = None
    for line in text.splitlines():
        match = ATTEMPT_RE.fullmatch(line)
        if match or line.startswith(GOAL_LINE):
            if current is not None:
                attempts.append(Attempt(*current))
            current = [match.group(3), match.group(2), match.group(1), False] if match else None
        elif current is not None and line.startswith(ERROR_NOTICES):
            current[3] = True
    if current is not None:
        attempts.append(Attempt(*current))
    return attempts


@dataclass
class ReplayCount:
    """What the output of a compilation in reconstr mode and the results it
    left say about its replays (count_replays).  replays, no_result and
    unreplayed_contradictory are the columns of replays.tsv; the lists hold
    the (prover, cell, goal) of the replays the hook did not account for,
    each of which leaves the compilation unfinished."""

    replays: int
    no_result: int
    unreplayed_contradictory: int
    # Replayable inputs without an attempt line: a replay skipped or never
    # reached.
    missing: list[tuple]
    # Attempts without a result and without the hook's error notice: a
    # replay that was killed.
    unexplained: list[tuple]
    # Attempt lines of no replayable input of the compilation, or a second
    # one of an input: the hook read an output the run did not give it.
    unexpected: list[tuple]
    # Results that do not match their path (result_mismatches).
    mismatched: list[str]

    @property
    def finished(self) -> bool:
        return not self.missing and not self.unexplained and not self.unexpected and not self.mismatched


def count_replays(out: Path, replay: Replay, last: dict[tuple, dict], text: str) -> ReplayCount:
    """The replays of REPLAY, from TEXT, the output of its compilation, and
    the results on disk; LAST is last_runs(OUT).  Every input whose status
    the plugin replays (replay.statuses) must have one attempt line, and no
    other output may have one.  An attempt with a result is a replay; one
    without a result but with the hook's error notice is a replay that
    raised, a result of no reconstruction (no_result); one with neither was
    killed.  Every result must match its path (result_mismatches).
    unreplayed_contradictory counts the ContradictoryAxioms inputs without
    an attempt line: the outputs a legacy plugin leaves unreplayed; for any
    other arm it is 0 in a finished compilation, such an input being
    replayable."""
    replayable = {
        (key[3], key[2], key[4]) for key in replay.inputs if last[key]["status"] in replay.statuses
    }
    attempts = replay_attempts(text)
    seen: set[tuple] = set()
    unexpected, unexplained, no_result = [], [], 0
    for attempt in attempts:
        name = (attempt.prover, attempt.cell, attempt.goal)
        if name not in replayable or name in seen:
            unexpected.append(name)
            continue
        seen.add(name)
        if result_path(out, replay.arm, replay.round, *name).exists():
            continue
        if attempt.notice:
            no_result += 1
        else:
            unexplained.append(name)
    return ReplayCount(
        len(attempts), no_result,
        sum(last[key]["status"] == CONTRADICTORY_AXIOMS and (key[3], key[2], key[4]) not in seen
            for key in replay.inputs),
        sorted(replayable - seen), unexplained, unexpected, result_mismatches(out, replay),
    )


@dataclass
class Completeness:
    """The state of the expected cells and compilations of a run: those not
    finished, and among them those whose last row is infrastructure-missing,
    as keys in the order of expected_cells and expected_replays; and the arms
    without a finished generation."""

    expected: int
    unfinished: list[tuple]
    infrastructure_missing: list[tuple]
    ungenerated: list[str]
    replays_expected: int
    replays_unfinished: list[tuple]
    replays_infrastructure_missing: list[tuple]

    @property
    def complete(self) -> bool:
        return not self.unfinished and not self.ungenerated and not self.replays_unfinished


@dataclass(frozen=True)
class Tables:
    """runs.tsv and replays.tsv, each read once: the last row of each cell
    of a round (last_runs), the line that holds it (run_lines), and the last
    row of each compilation (last_replays)."""

    last: dict[tuple, dict]
    lines: dict[tuple, int]
    replays: dict[tuple, dict]


def read_tables(out: Path) -> Tables:
    rows = run_rows(out)
    return Tables(last_of(rows), lines_of(rows), last_replays(out))


def completeness(out: Path, manifest: dict, tables: Tables | None = None) -> Completeness:
    """The state of the run of OUT, judged from TABLES, read_tables(OUT)
    when it is not given: a reader that uses the rows of the tables passes
    those it read, so that what it uses is what was judged."""
    if tables is None:
        tables = read_tables(out)
    last, lines, done = tables.last, tables.lines, tables.replays
    expected = expected_cells(out, manifest)
    unfinished = [key for key in expected if key not in last or not row_is_finished(out, last[key], last)]
    generated = set(generated_arms(manifest))
    replays = expected_replays(out, manifest)
    replays_unfinished = [
        replay.key for replay in replays
        if replay.key not in done or not replay_is_finished(out, done[replay.key], replay, last, lines)
    ]
    return Completeness(
        len(expected), unfinished,
        [key for key in unfinished if key in last and last[key]["status"] == INFRASTRUCTURE_MISSING],
        [arm.name for arm in manifest_arms(manifest) if arm.name not in generated],
        len(replays), replays_unfinished,
        [key for key in replays_unfinished if key in done and done[key]["status"] == INFRASTRUCTURE_MISSING],
    )


def unfinished_detail(what: str, expected: int, unfinished: list[tuple], infrastructure: list[tuple],
                      logs: str, list_unfinished: bool = False) -> str:
    """The part of a verdict on the unfinished cells or compilations, with
    the first NAMED_CELLS of the infrastructure-missing ones (keys whose
    second part is the round) and, with LIST_UNFINISHED, of the unfinished
    ones."""
    text = (f"{len(unfinished)} of {expected} {what} not finished, "
            f"{len(infrastructure)} infrastructure-missing")
    if infrastructure:
        text += f" ({named([key_text(key) for key in infrastructure])}; their logs are in {logs})"
    if list_unfinished and unfinished:
        text += f"; not finished: {named([key_text(key) for key in unfinished])}"
    return text


def completeness_details(state: Completeness, list_unfinished: bool = False) -> list[str]:
    """What is unfinished in a run, part after part (unfinished_detail): the
    cells, the compilations when one is unfinished, the arms not
    generated."""
    details = [unfinished_detail("cells", state.expected, state.unfinished, state.infrastructure_missing,
                                 "<arm>/round<r>/logs/", list_unfinished)]
    if state.replays_unfinished:
        details.append(unfinished_detail(
            "replay compilations", state.replays_expected, state.replays_unfinished,
            state.replays_infrastructure_missing, "<arm>/round<r>/logs/reconstr/", list_unfinished,
        ))
    if state.ungenerated:
        details.append(f"arms not generated: {' '.join(state.ungenerated)}")
    return details


@contextlib.contextmanager
def reading(out: Path):
    """Hold a shared lock on OUT's LOCK for the block, for a reader of the
    result directory: the runner holds the lock exclusively while it works
    on OUT, so nothing changes OUT while the block reads it.  The lock file
    is opened read-only and nothing is written.  A directory without one was
    not written by the runner, and one whose lock the runner holds is in
    use: both are refused."""
    path = out / LOCK
    try:
        fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC)
    except FileNotFoundError:
        raise LayoutError(f"{out}: no {LOCK}: not a result directory of the paired runner") from None
    except OSError as error:
        raise LayoutError(f"{path}: {error.strerror}") from None
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            raise LayoutError(f"{out} is in use by a run: the runner holds {path}") from None
        yield
    finally:
        os.close(fd)


def rotated(names: list[str], round_number: int) -> list[str]:
    """The order of the arms in a round: round 1 takes them in arm order, and
    each later round starts one arm further on."""
    if not names:
        return []
    shift = (round_number - 1) % len(names)
    return names[shift:] + names[:shift]
