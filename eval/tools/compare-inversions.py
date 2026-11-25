#!/usr/bin/env python3
"""Compare the inversion axioms of two problems, or of two trees of problems,
up to the numbering of variables and of lifted symbols (inversions.py).

Usage:
  compare-inversions.py LEFT RIGHT

LEFT and RIGHT are two problem files, or two directories: then every *.p file
under either, by its path relative to it, is compared with the file of the
same path under the other, and a file that one of them lacks is a difference.
For each difference one line names the file and the axiom, followed by the
normal form of each side's record, or "absent"; then a last line counts the
problems, the inversion axioms (the names either side of a problem has) and
the differences.

Exit status: 0 without a difference, 1 with one, 2 for a usage error, a
file that cannot be read or a line that begins as an inversion axiom and is
not a one-line record (inversions.InversionError)."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import inversions  # noqa: E402


def problem_files(root: Path) -> set[Path]:
    return {path.relative_to(root) for path in root.rglob("*.p") if path.is_file()}


def pairs(left: Path, right: Path) -> list[tuple[str, Path | None, Path | None]]:
    """The problems to compare: (the name shown, LEFT's file, RIGHT's file),
    a side without the file None."""
    if left.is_file() and right.is_file():
        return [(f"{left} {right}", left, right)]
    if left.is_dir() and right.is_dir():
        ours, theirs = problem_files(left), problem_files(right)
        return [(str(path), left / path if path in ours else None, right / path if path in theirs else None)
                for path in sorted(ours | theirs)]
    raise OSError(f"{left} and {right} are not two problem files or two directories")


def axioms_of(path: Path) -> dict[str, list[str]]:
    try:
        return inversions.inversion_axioms(path.read_text(encoding="utf-8"))
    except inversions.InversionError as error:
        raise inversions.InversionError(f"{path}: {error}") from None


def side(forms: tuple[str, ...]) -> str:
    return " ; ".join(forms) or "absent"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="compare-inversions.py",
        description="Compare the inversion axioms of two problems or trees of problems "
                    "up to the numbering of variables and of lifted symbols.")
    parser.add_argument("left", type=Path, metavar="LEFT")
    parser.add_argument("right", type=Path, metavar="RIGHT")
    args = parser.parse_args(argv)
    problems = axioms = found = 0
    try:
        for shown, left, right in pairs(args.left, args.right):
            problems += 1
            if left is None or right is None:
                found += 1
                print(f"{shown}: only under {args.left if right is None else args.right}")
                continue
            result = inversions.compare(axioms_of(left), axioms_of(right))
            axioms += result.axioms
            for difference in result.differences:
                found += 1
                print(f"{shown}: {difference.name} differs")
                print(f"  left:  {side(difference.left)}")
                print(f"  right: {side(difference.right)}")
    except (OSError, UnicodeDecodeError, inversions.InversionError) as error:
        print(f"compare-inversions.py: {error}", file=sys.stderr)
        return 2
    print(f"compared {problems} problems, {axioms} inversion axioms: {found} differences")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
