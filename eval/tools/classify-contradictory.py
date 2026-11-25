#!/usr/bin/env python3
"""Attribute the core of a ContradictoryAxioms prover output to its bundles.

Usage:
  classify-contradictory.py --prover PROVER [--expect-output-sha256 HASH]
      [--full-global-slice] [--slice-dir DIR] [--log TSV] [--problem-id ID]
      PROBLEM.p SIDECAR.prov OUTPUT

PROBLEM.p is a problem the plugin wrote, SIDECAR.prov its provenance sidecar
(Provers.publish_atp: the hook's <name>.prov, hammer_dump's <file>.prov) and
OUTPUT the output of PROVER (eprover, vampire, z3 or cvc4) on the problem, as
eval/atp/Makefile stores it.  One verdict is printed:

  context-dependent  the core is complete and at least one name it cites has
                     a goal or hyp: origin.  This does not prove that the
                     goal or the hypotheses were needed.
  global-only        the core is complete and every name it cites has only
                     global: and background origins: an alarm about the
                     global declarations, to be reproduced.
  unknown            the reason is printed on stderr.  Every one of the
                     following gives unknown, and nothing else does: a
                     problem that cannot be read or is not in the form the
                     plugin writes; a missing or malformed sidecar, or one
                     whose recorded hash is not the SHA-256 of the problem's
                     bytes or whose names are not those of the problem's
                     formulas; an output that cannot be read or, with
                     --expect-output-sha256, whose bytes do not have that
                     hash; an output without exactly one status line, or
                     whose status is not ContradictoryAxioms; a core that is
                     unreadable, incomplete or empty; a core that cites a
                     name the sidecar does not list.

The problem and the sidecar are bound by the recorded hash and the output by
--expect-output-sha256, which a caller takes from the record that binds the
output to the problem; file names and core names are never trusted for it.
Without the option, an output of another problem is caught only when its core
cites a name the sidecar lacks.

The origin background covers the fixed background axioms of every
translation and the definitional axioms the TPTP writer adds ($adef_,
$tdef_), those about a symbol of a hypothesis or of the goal included.  Such
an axiom defines an arity variant or the type predicate of one symbol in
terms of that symbol, and no global or background axiom mentions a symbol of
a hypothesis or of the goal or what the writer defines from it, so the axiom
extends the global and background axioms conservatively: a contradiction
among it and them is a contradiction of them alone, and global-only is sound
for a core that cites it.  A global slice may therefore mention a local
symbol through such a definition.

The core is read by read_core of prover_core.py, whose header says how the
status line and the names are read and when a core is complete; an
unreadable or incomplete core gives unknown.

For a global-only verdict, <name>.global-slice.p is written to the slice
directory (--slice-dir, the current directory by default), where <name> is
the problem's file name without ".p": the formulas of the problem that the
core cites, in the problem's order, and the problem's conjecture replaced by
$false, so with no formula of the goal or of a hypothesis.  With
--full-global-slice, every unknown verdict reached once the problem and the
sidecar have been read and found to match writes <name>.full-global-slice.p
instead, whatever the reason for the verdict: an unreadable output, one
without the expected SHA-256, a status other than ContradictoryAxioms, an
incomplete, unreadable or empty core, or one citing a name the sidecar does
not list.  It holds every formula of the problem whose origins are only
global: and background, and $false as the conjecture.  It is a diagnostic of
the problem and leaves the verdict unknown.

A slice is never to be written beside the problem, since the harness would
take a *.p there for a problem to run.  Its name does not distinguish the
provers or the cells (predictor and premise count) of one goal, so the
caller gives each prover and each cell its own slice directory.

With --log TSV, a row problem_id, input_sha256, prover, verdict is appended
to TSV (tab-separated, with a header when the file is empty or new), whatever
the verdict.  problem_id is --problem-id, by default PROBLEM.p as given, and
input_sha256 the SHA-256 of the problem's bytes, or "-" when they cannot be
read.  The row is appended and the verdict printed before any slice is
written, so a failure to write a slice loses neither.

Exit status: 0 for every verdict; 2 for a usage error; 1 when the row could
not be appended to the log or a slice could not be written, each failure
reported in one line on stderr after which the verdict is still printed.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from dataclasses import dataclass
from pathlib import Path

from inversions import RECORD_RE
from prover_core import PROVERS, CoreError, read_core

LOG_HEADER = ("problem_id", "input_sha256", "prover", "verdict")
SHA256_RE = re.compile(r"[0-9a-f]{64}")
SIDECAR_HEADER_RE = re.compile(r"# sha256 ([0-9a-f]{64})")
ORIGIN_RE = re.compile(r"goal|background|(?:hyp|global):.+")


class Unknown(Exception):
    """The reason for an unknown verdict."""


@dataclass
class Problem:
    sha256: str
    formulas: dict[str, str]  # name -> line, in the problem's order
    conjecture: str


def sha256_hex(text: str) -> str:
    if not SHA256_RE.fullmatch(text):
        raise argparse.ArgumentTypeError(f"not a lowercase SHA-256: {text}")
    return text


def problem_id(text: str) -> str:
    if not text or "\t" in text or "\n" in text:
        raise argparse.ArgumentTypeError("a problem id is not empty and has no tab or newline")
    return text


def read_problem(path: Path, data: bytes) -> Problem:
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Unknown(f"the problem {path} is not text") from None
    formulas: dict[str, str] = {}
    conjectures = []
    for line in text.splitlines():
        if not line:
            continue
        match = RECORD_RE.fullmatch(line)
        if match is None or match.group(1) in formulas:
            raise Unknown(f"the problem {path} is not in the form the plugin writes: {line[:80]}")
        formulas[match.group(1)] = line
        if match.group(2) == "conjecture":
            conjectures.append(match.group(1))
    if len(conjectures) != 1:
        raise Unknown(f"the problem {path} has {len(conjectures)} conjectures")
    return Problem(hashlib.sha256(data).hexdigest(), formulas, conjectures[0])


def read_sidecar(path: Path, problem: Problem) -> dict[str, tuple[str, ...]]:
    """The origins of every formula of PROBLEM, as SIDECAR records them."""
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except FileNotFoundError:
        raise Unknown(f"no sidecar {path}") from None
    except (OSError, UnicodeDecodeError) as error:
        raise Unknown(f"cannot read the sidecar {path}: {error}") from None
    header = SIDECAR_HEADER_RE.fullmatch(lines[0]) if lines else None
    if header is None:
        raise Unknown(f"the sidecar {path} does not begin with its problem's hash")
    if header.group(1) != problem.sha256:
        raise Unknown(f"the hash the sidecar {path} records is not that of the problem")
    origins: dict[str, tuple[str, ...]] = {}
    for line in lines[1:]:
        fields = line.split("\t")
        listed = tuple(fields[1].split(",")) if len(fields) == 2 else ()
        if (not fields[0] or fields[0] in origins or not listed
                or not all(ORIGIN_RE.fullmatch(origin) for origin in listed)):
            raise Unknown(f"malformed line in the sidecar {path}: {line[:80]}")
        origins[fields[0]] = listed
    if origins.keys() != problem.formulas.keys():
        raise Unknown(f"the sidecar {path} does not list the formulas of the problem")
    return origins


def attribute(core: list[str], origins: dict[str, tuple[str, ...]]) -> str:
    for name in core:
        if name not in origins:
            raise Unknown(f"the core cites {name}, which the sidecar does not list")
    if any(origin == "goal" or origin.startswith("hyp:")
           for name in core for origin in origins[name]):
        return "context-dependent"
    return "global-only"


def is_global(origins: tuple[str, ...]) -> bool:
    return all(origin == "background" or origin.startswith("global:") for origin in origins)


def slice_text(problem: Problem, names: set[str]) -> str:
    """The formulas NAMES of PROBLEM, in its order, with $false to prove."""
    lines = [line for name, line in problem.formulas.items() if name in names]
    lines.append(f"fof('{problem.conjecture}', conjecture, $false).")
    return "".join(line + "\n" for line in lines)


def append_log(path: Path, row: tuple[str, ...]) -> None:
    text = "\t".join(row) + "\n"
    if not path.exists() or path.stat().st_size == 0:
        text = "\t".join(LOG_HEADER) + "\n" + text
    with path.open("a", encoding="utf-8") as log:
        log.write(text)


def report_write_error(what: str, path: Path, error: OSError) -> None:
    print(f"classify-contradictory: cannot write {what} {path}: {error.strerror or error}",
          file=sys.stderr)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Attribute the core of a ContradictoryAxioms prover output to its bundles.",
        epilog="Exit status: 0 for every verdict, 2 for a usage error, 1 when the log row "
               "or a slice could not be written (the verdict is printed all the same).")
    parser.add_argument("--prover", required=True, choices=PROVERS)
    parser.add_argument("--expect-output-sha256", type=sha256_hex,
                        help="require the bytes of OUTPUT to have this SHA-256")
    parser.add_argument("--full-global-slice", action="store_true",
                        help="for every unknown verdict reached once the problem and the "
                             "sidecar match, whatever its reason (the output, its hash, its "
                             "status or its core), write <name>.full-global-slice.p: every "
                             "formula with only global: and background origins")
    parser.add_argument("--slice-dir", type=Path, default=Path("."),
                        help="the directory of the slices (default: the current directory); "
                             "never the problem's, where the harness would take a *.p for a "
                             "problem, and one per prover and cell, since the slice's name "
                             "<name>.global-slice.p does not distinguish them")
    parser.add_argument("--log", type=Path,
                        help="append the row problem_id, input_sha256, prover, verdict to "
                             "this TSV")
    parser.add_argument("--problem-id", type=problem_id,
                        help="the problem_id of the log row (default: PROBLEM.p as given)")
    parser.add_argument("problem", type=Path)
    parser.add_argument("sidecar", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    stem = args.problem.name.removesuffix(".p")
    input_sha256 = "-"
    origins = None
    slices: dict[Path, str] = {}
    try:
        try:
            data = args.problem.read_bytes()
        except OSError as error:
            raise Unknown(f"cannot read the problem {args.problem}: {error}") from None
        input_sha256 = hashlib.sha256(data).hexdigest()
        problem = read_problem(args.problem, data)
        origins = read_sidecar(args.sidecar, problem)
        core = read_core(args.prover, args.output, args.expect_output_sha256, "ContradictoryAxioms")
        verdict = attribute(core, origins)
        if verdict == "global-only":
            slices[args.slice_dir / f"{stem}.global-slice.p"] = slice_text(problem, set(core))
    except (Unknown, CoreError) as reason:
        verdict = "unknown"
        print(f"classify-contradictory: unknown: {reason}", file=sys.stderr)
        if args.full_global_slice and origins is not None:
            names = {name for name, listed in origins.items() if is_global(listed)}
            slices[args.slice_dir / f"{stem}.full-global-slice.p"] = slice_text(problem, names)
    status = 0
    if args.log is not None:
        try:
            append_log(args.log, (args.problem_id or str(args.problem), input_sha256,
                                  args.prover, verdict))
        except OSError as error:
            report_write_error("to the log", args.log, error)
            status = 1
    print(verdict, flush=True)
    for path, text in slices.items():
        try:
            path.write_text(text, encoding="utf-8")
        except OSError as error:
            report_write_error("the slice", path, error)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
