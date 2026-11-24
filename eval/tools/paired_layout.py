"""The result tree of the paired runner (run-paired-eval.sh): its layout, the
arms, the run manifest, the two tables and what makes a cell finished, for the
runner and for the tools that read its results.

DIR/manifest.json        the settings of the run, its number of rounds and its
                         arms, in arm order
DIR/list.txt             a copy of the --list file
DIR/runs.tsv             one row per prover run or tied cell (RUNS_COLUMNS)
DIR/run.lock             held by the invocation working on DIR
DIR/<arm>/problems/<cell>/<goal>.{p,prov,meta}
DIR/<arm>/problems.tsv   one row per problem file (PROBLEMS_COLUMNS)
DIR/<arm>/generation.log the commands of the generation and their output
DIR/<arm>/work/          the arm's eval working copy: problems/ (the hooked
                         sources) and logs/atp/; absent for an external arm
DIR/<arm>/based-on       an external arm only: the arm whose sources replay it
DIR/<arm>/round<r>/atp/o/<prover>-<cell>/<goal>.p
                         the filtered prover output, where the hook's reconstr
                         mode reads it
DIR/<arm>/round<r>/logs/<prover>-<cell>/<goal>.log
                         what each run of the cell printed, for a run that
                         printed anything or did not finish
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shlex
from dataclasses import asdict, dataclass
from pathlib import Path

MANIFEST = "manifest.json"
LIST_COPY = "list.txt"
RUNS = "runs.tsv"
LOCK = "run.lock"
PROBLEMS = "problems.tsv"
BASED_ON = "based-on"
# The entries of DIR that are not arms, and so are no arm's name.
RUN_FILES = frozenset((MANIFEST, LIST_COPY, RUNS, LOCK))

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
    "goal", "cell", "sha256", "prov_sha256", "bytes", "formulas",
    "lifted_symbols", "symbols_by_arity",
)
RUNS_COLUMNS = (
    "arm", "round", "cell", "prover", "goal", "problem_sha256", "prov_sha256",
    "output_sha256", "status", "cpu_seconds", "kind", "source_arm",
)
# The key of a cell of a round: a row of runs.tsv is its record.
RUN_KEY = ("arm", "round", "cell", "prover", "goal")
# The value of prov_sha256 for a problem without a sidecar, and of
# output_sha256 and cpu_seconds in a row without a run.
ABSENT = "absent"
NONE = "-"
INFRASTRUCTURE_MISSING = "infrastructure-missing"
# The status of an output without a status line.
NO_STATUS = "none"

ARM_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._+-]*")


class LayoutError(Exception):
    """A malformed input or result tree; the message says what and where."""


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
    for number, line in enumerate(path.read_text().splitlines(), 1):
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
    lines = path.read_text().splitlines()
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


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def arm_dir(out: Path, arm: str) -> Path:
    return out / arm


def work_dir(out: Path, arm: str) -> Path:
    return out / arm / "work"


def problems_dir(out: Path, arm: str, cell: str) -> Path:
    return out / arm / "problems" / cell


def problems_tsv(out: Path, arm: str) -> Path:
    return out / arm / PROBLEMS


def round_dir(out: Path, arm: str, round_number: int) -> Path:
    return out / arm / f"round{round_number}"


def output_path(out: Path, arm: str, round_number: int, prover: str, cell: str, goal: str) -> Path:
    return round_dir(out, arm, round_number) / "atp" / "o" / f"{prover}-{cell}" / f"{goal}.p"


def run_log_path(out: Path, arm: str, round_number: int, prover: str, cell: str, goal: str) -> Path:
    return round_dir(out, arm, round_number) / "logs" / f"{prover}-{cell}" / f"{goal}.log"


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
    text = path.read_text()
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


def read_problems(out: Path, arm: str) -> list[dict]:
    return read_tsv(problems_tsv(out, arm), PROBLEMS_COLUMNS)


def run_key(row: dict) -> tuple:
    """The RUN_KEY of a row, with the round as a number."""
    return tuple(int(row[column]) if column == "round" else row[column] for column in RUN_KEY)


def last_runs(out: Path) -> dict[tuple, dict]:
    """The last row of runs.tsv for each cell of a round.  A cell is run again
    when it is not finished, so a later row replaces an earlier one."""
    path = out / RUNS
    if not path.exists():
        return {}
    return {run_key(row): row for row in read_tsv(path, RUNS_COLUMNS)}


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


def read_manifest(out: Path) -> dict:
    return json.loads((out / MANIFEST).read_text())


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


def problem_mismatches(out: Path, arm: str) -> list[str]:
    """The problem files of ARM that are missing or differ from their row in
    its problems.tsv, a sidecar included (a sidecar recorded absent must be
    absent)."""
    found = []
    for row in read_problems(out, arm):
        problem = problems_dir(out, arm, row["cell"]) / f"{row['goal']}.p"
        sidecar = problem.with_suffix(".prov")
        if not problem.is_file() or sha256_file(problem) != row["sha256"]:
            found.append(str(problem))
        if row["prov_sha256"] == ABSENT:
            if sidecar.exists():
                found.append(str(sidecar))
        elif not sidecar.is_file() or sha256_file(sidecar) != row["prov_sha256"]:
            found.append(str(sidecar))
    return found


def expected_cells(out: Path, manifest: dict) -> list[tuple]:
    """The keys (RUN_KEY) of the cells the run is expected to hold: for every
    generated arm, every problem of its problems.tsv, every round of the run
    and every prover of its settings.  An arm without a finished generation
    has none; a goal of the list without a problem in an arm has none in it."""
    rounds = range(1, manifest_rounds(manifest) + 1)
    provers = manifest["settings"]["provers"]
    return [
        (arm, round_number, row["cell"], prover, row["goal"])
        for arm in generated_arms(manifest)
        for row in read_problems(out, arm)
        for round_number in rounds
        for prover in provers
    ]


@dataclass
class Completeness:
    """The state of the expected cells of a run: those not finished, and
    among them those whose last row is infrastructure-missing, as keys in
    the order of expected_cells; and the arms without a finished generation."""

    expected: int
    unfinished: list[tuple]
    infrastructure_missing: list[tuple]
    ungenerated: list[str]

    @property
    def complete(self) -> bool:
        return not self.unfinished and not self.ungenerated


def completeness(out: Path, manifest: dict) -> Completeness:
    last = last_runs(out)
    expected = expected_cells(out, manifest)
    unfinished = [key for key in expected if key not in last or not row_is_finished(out, last[key], last)]
    generated = set(generated_arms(manifest))
    return Completeness(
        len(expected), unfinished,
        [key for key in unfinished if key in last and last[key]["status"] == INFRASTRUCTURE_MISSING],
        [arm.name for arm in manifest_arms(manifest) if arm.name not in generated],
    )


def rotated(names: list[str], round_number: int) -> list[str]:
    """The order of the arms in a round: round 1 takes them in arm order, and
    each later round starts one arm further on."""
    if not names:
        return []
    shift = (round_number - 1) % len(names)
    return names[shift:] + names[:shift]
