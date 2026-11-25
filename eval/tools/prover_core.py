"""The names of the input formulas that a prover output cites: its core, read
from the output of E, Vampire, Z3 or CVC4 as eval/atp/Makefile stores it.

The output has exactly one status line, read in the grammar of
szs_status.py, and its status is the one the caller expects.  A name is
read as the problem spells it, between the quotes of an atom; a prover may
print one without the quotes.  A core is complete when:

  eprover, vampire  the output, filtered by the grep of eval/atp/Makefile,
                    has one "SZS output start" line and, after it, one
                    "SZS output end" line of the same kind, and every other
                    line that is not blank and does not begin with '#' or
                    '%' lies between them and ends in the record
                    file(SOURCE, NAME)). of one input formula.
  cvc4              likewise, every line of the unsat core between the two
                    lines being one name, quoted or bare.
  z3                the output has one "SZS core" line, which lists the
                    names as |NAME| tokens separated by blanks, and no other
                    line that is not blank and does not begin with '#' or
                    '%'.

and it cites at least one name.  Anything else is an unreadable or
incomplete core.  classify-contradictory.py and summarize-kinds.py read
cores through read_core."""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

from szs_status import SZS_STATUS_RE

PROVERS = ("eprover", "vampire", "z3", "cvc4")
SZS_OUTPUT_RE = re.compile(r"^[#%]?[ \t\r]*SZS[ \t\r]+output[ \t\r]+(start|end)[ \t\r]+(\S+)")
Z3_CORE_RE = re.compile(r"^[#%]?[ \t\r]*SZS[ \t\r]+core(?:[ \t\r](.*))?$")
Z3_TOKENS_RE = re.compile(r"(?:[ \t\r]*\|(?:'[^']*'|[^|' \t\r]+)\|)*[ \t\r]*")
Z3_TOKEN_RE = re.compile(r"\|(?:'([^']*)'|([^|' \t\r]+))\|")
# The trailing file(SOURCE, NAME)). of a proof record of E or Vampire.
FILE_RECORD_RE = re.compile(
    r"file\((?:'[^']*'|[^,()']*),[ \t]*(?:'([^']*)'|([^ \t,()']+))[ \t]*\)\)\.[ \t\r]*$"
)
CORE_ATOM_RE = re.compile(r"'([^']*)'|([^ \t\r']+)")


class CoreError(Exception):
    """Why the core of an output cannot be read, in one line."""


def output_lines(path: Path, expected_sha256: str | None, status: str) -> list[str]:
    """The lines of the output PATH, whose one status line names STATUS and
    whose bytes, with EXPECTED_SHA256, have that hash."""
    try:
        data = path.read_bytes()
    except OSError as error:
        raise CoreError(f"cannot read the output {path}: {error}") from None
    if expected_sha256 is not None and hashlib.sha256(data).hexdigest() != expected_sha256:
        raise CoreError(f"the output {path} does not have the expected SHA-256")
    try:
        lines = data.decode("utf-8").splitlines()
    except UnicodeDecodeError:
        raise CoreError(f"the output {path} is not text") from None
    statuses = [match.group(1) for match in map(SZS_STATUS_RE.match, lines) if match]
    if len(statuses) != 1:
        raise CoreError(f"the output {path} has {len(statuses)} status lines")
    if statuses[0] != status:
        raise CoreError(f"the status of the output {path} is {statuses[0]}")
    return lines


def is_record(line: str) -> bool:
    return bool(line.strip()) and line[0] not in "#%"


def block_core(lines: list[str], read_name) -> list[str]:
    """The names of the records between the output's start and end lines."""
    markers = [(index, match.group(1), match.group(2))
               for index, match in enumerate(map(SZS_OUTPUT_RE.match, lines)) if match]
    if ([marker[1] for marker in markers] != ["start", "end"]
            or markers[0][2] != markers[1][2]):
        raise CoreError("incomplete core: no single start and end of its output")
    start, end = markers[0][0], markers[1][0]
    names = []
    for index, line in enumerate(lines):
        if not is_record(line):
            continue
        if not start < index < end:
            raise CoreError(f"incomplete core: a record outside its output: {line[:80]}")
        names.append(read_name(line))
    return names


def proof_record_name(line: str) -> str:
    match = FILE_RECORD_RE.search(line)
    if match is None:
        raise CoreError(f"unreadable core: no file(SOURCE, NAME) record: {line[:80]}")
    return match.group(1) if match.group(1) is not None else match.group(2)


def core_atom_name(line: str) -> str:
    match = CORE_ATOM_RE.fullmatch(line.strip())
    if match is None:
        raise CoreError(f"unreadable core: not a name: {line[:80]}")
    return match.group(1) if match.group(1) is not None else match.group(2)


def z3_core(lines: list[str]) -> list[str]:
    cores = [match.group(1) or "" for match in map(Z3_CORE_RE.match, lines) if match]
    if len(cores) != 1 or sum(map(is_record, lines)) != 0:
        raise CoreError("incomplete core: no single SZS core line, or other output")
    if not Z3_TOKENS_RE.fullmatch(cores[0]):
        raise CoreError(f"unreadable core: {cores[0][:80]}")
    return [quoted if quoted is not None else bare
            for quoted, bare in Z3_TOKEN_RE.findall(cores[0])]


def read_core(prover: str, path: Path, expected_sha256: str | None, status: str) -> list[str]:
    """The names the output PATH of PROVER cites, in the order of the
    output, from a complete core of an output with the status STATUS."""
    lines = output_lines(path, expected_sha256, status)
    if prover == "z3":
        names = z3_core(lines)
    elif prover == "cvc4":
        names = block_core(lines, core_atom_name)
    else:
        names = block_core(lines, proof_record_name)
    if not names:
        raise CoreError("empty core")
    return names
