#!/usr/bin/env python3
"""Check that E and Vampire cannot refute the axioms of generated problems.

DIR holds the .p files of one premise selector and count, such as
OUT/configs/NAME/cells/knn-32 of a run-configs.py run.  The conjecture of each
lemma listed in LEMMAS (corpora/CORPUS/consistency-lemmas.txt) is replaced by
$false and both provers run on the result.  Each refutation is printed; the
exit status is 1 when there is one, or when a run gave no SZS status.

A lemma with contradictory hypotheses is refutable however good the translation
is, hence the lists.  --curate prints a list: the lemmas of DIR that neither
prover refutes.  Give it more time than the check gets, so that a lemma whose
refutation is merely slow is not listed."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

EVAL = Path(__file__).resolve().parent
CONJECTURE = re.compile(r"^fof\(('[^']*'|[^,']*),\s*conjecture,.*\)\.\s*$", re.M)
AXIOM = re.compile(r"^fof\(('[^']*'|[^,']*),\s*axiom,", re.M)
SZS = re.compile(r"SZS status (\w+)")
REFUTED = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}


def statuses(problems, seconds, jobs):
    """The SZS statuses of E and Vampire on PROBLEMS without their conjectures,
    by prover and lemma, with the rules of eval/atp/Makefile."""
    found = {}
    with tempfile.TemporaryDirectory() as tmp:
        for prover in ("eprover", "vampire"):
            work = Path(tmp, prover)
            (work / "i" / "f").mkdir(parents=True)
            for problem in problems:
                text, count = CONJECTURE.subn(r"fof(\1, conjecture, $false).", problem.read_text())
                if count != 1:
                    sys.exit(f"{problem}: {count} conjectures")
                if prover == "eprover":
                    # E selects axioms by the symbols of the conjecture, so it
                    # would drop them all for $false.  It keeps hypotheses.
                    text = AXIOM.sub(r"fof(\1, hypothesis,", text)
                (work / "i" / "f" / problem.name).write_text(text)
            # A prover killed at its limit fails its rule; its output is empty.
            subprocess.run(["make", "-s", "-k", "-j", str(jobs), "-f", EVAL / "atp" / "Makefile",
                            f"TIM={seconds}", prover], cwd=work, stderr=subprocess.DEVNULL)
            for problem in problems:
                output = work / "o" / prover / problem.name
                text = output.read_text(errors="replace") if output.is_file() else ""
                found[prover, problem.stem] = set(SZS.findall(text))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("dir", type=Path, metavar="DIR")
    parser.add_argument("lemmas", type=Path, nargs="?", metavar="LEMMAS")
    parser.add_argument("--curate", action="store_true")
    parser.add_argument("--time", type=int, metavar="SECONDS",
                        help="the limit of a prover run (default: 2, with --curate 10)")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2),
                        help="(default: half the CPUs, %(default)s)")
    args = parser.parse_args()
    if args.curate == (args.lemmas is not None):
        parser.error("give either LEMMAS or --curate")
    problems = sorted(args.dir.glob("*.p"))
    if not args.curate:
        lines = map(str.strip, args.lemmas.read_text().splitlines())
        listed = {line for line in lines if line and not line.startswith("#")}
        problems = [problem for problem in problems if problem.stem in listed]
    if not problems:
        sys.exit(f"no problem to check in {args.dir}")
    found = statuses(problems, args.time or (10 if args.curate else 2), args.jobs)
    if args.curate:
        for problem in problems:
            runs = [found[prover, problem.stem] for prover in ("eprover", "vampire")]
            if all(run and not run & REFUTED for run in runs):
                print(problem.stem)
        return
    refuted = sorted(run for run in found if found[run] & REFUTED)
    silent = sorted(run for run in found if not found[run])
    for prover, lemma in refuted:
        print(f"REFUTED {lemma} by {prover}")
    for prover, lemma in silent:
        print(f"NO STATUS {lemma} from {prover}")
    print(f"{len(problems)} lemmas: {len(refuted)} refutations, {len(silent)} runs without a status")
    sys.exit(1 if refuted or silent else 0)


if __name__ == "__main__":
    main()
