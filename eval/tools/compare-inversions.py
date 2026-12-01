#!/usr/bin/env python3
"""Compare the inversion axioms of two problems, or of two trees of problems,
up to the numbering of variables and of lifted symbols (inversions.py); or
compare two whole problems up to the numbers the translation mints.

Usage:
  compare-inversions.py LEFT RIGHT
  compare-inversions.py --whole-file LEFT RIGHT

LEFT and RIGHT are two problem files, or two directories: then every *.p file
under either, by its path relative to it, is compared with the file of the
same path under the other, and a file that one of them lacks is a difference.
For each difference one line names the file and the axiom, followed by the
normal form of each side's record, or "absent"; then a last line counts the
problems, the inversion axioms (the names either side of a problem has) and
the differences.

Exit status: 0 without a difference, 1 with one, 2 for a usage error, two
directories that hold no *.p file, a file that cannot be read or a line
that begins as an inversion axiom and is not a one-line record
(inversions.InversionError).

With --whole-file, LEFT and RIGHT are two problem files.  It prints
"identical" when they have the same bytes.  Otherwise it prints "LEFT
RIGHT: " and the first of these differences that it finds, in this order:
"the line terminators differ", for two files with as many line terminators,
read from their bytes, and not the same ones; "the order of the records
differs", for two files that hold the same lines in another order; "a
record differs", when the lines of the two files renumbered
(inversions.renumbered: every minted number of a constant, a variable or a
record name renamed, one renaming for the whole file, the lines in an order
that does not depend on those numbers) differ; "the order of the records
differs", when the lines that a renaming cannot move, all but the records
whose names hold a minted number (inversions.moved_by_numbers), renamed, do
not stand in the same order in the two files.  When it finds none, it
prints "identical up to numbering".  After any of the last three it prints
the first two lines at one place, one of each side, that differ, of the
lines it compared in the order it compared them: the lines of the files,
the renumbered lines, or the lines a renaming cannot move, in the order of
the files.  It prints each as "line N: LINE", LINE renamed after
renumbering, or "absent" on a side that has run out of lines, and in full,
which can be long.

So "identical up to numbering" means that RIGHT is LEFT with its minted
numbers renamed one to one in the whole file and only records whose names
hold a minted number moved, which is how the writer's sort by name can
move records under a renaming (inversions.py), and that the two files do not
hold the same lines; two other problems never compare equal.  A renaming
that is not one to one in the whole file, such as one number renamed two
ways, is a difference.  Two problems that are one the other so renamed and
moved can compare unequal only where they hold the same lines, or where the
classes of inversions.renumbered leave lines of one form that the order of
the file decides (inversions.py).

Exit status of --whole-file: 0 identical, 3 identical up to numbering, 1 a
difference, 2 for a usage error or a file that cannot be read as UTF-8
text.  1 and 2 have the meaning they have without --whole-file; 3, an answer
only this mode gives, tells a numbering apart from equal bytes."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import re
from collections.abc import Iterable
from itertools import zip_longest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import inversions  # noqa: E402
from paired_layout import LayoutError, read_text  # noqa: E402

# The exit status of --whole-file for two files equal up to numbering only.
UP_TO_NUMBERING = 3
# A line terminator, as read_text reads one.
TERMINATOR_RE = re.compile(rb"\r\n|\r|\n")


def problem_files(root: Path) -> set[Path]:
    return {path.relative_to(root) for path in root.rglob("*.p") if path.is_file()}


def pairs(left: Path, right: Path) -> list[tuple[str, Path | None, Path | None]]:
    """The problems to compare: (the name shown, LEFT's file, RIGHT's file),
    a side without the file None."""
    if left.is_file() and right.is_file():
        return [(f"{left} {right}", left, right)]
    if left.is_dir() and right.is_dir():
        ours, theirs = problem_files(left), problem_files(right)
        if not ours | theirs:
            raise OSError(f"{left} and {right} hold no problem file *.p")
        return [(str(path), left / path if path in ours else None, right / path if path in theirs else None)
                for path in sorted(ours | theirs)]
    raise OSError(f"{left} and {right} are not two problem files or two directories")


def side(forms: tuple[str, ...]) -> str:
    return " ; ".join(forms) or "absent"


def whole_file(left: Path, right: Path) -> int:
    """Compare the problem files LEFT and RIGHT as --whole-file does,
    printing its answer; the exit status."""
    for argument, path in (("LEFT", left), ("RIGHT", right)):
        if not path.is_file():
            raise OSError(f"{argument} {path} is not a problem file")
    texts = [read_text(path) for path in (left, right)]
    data = [path.read_bytes() for path in (left, right)]
    if data[0] == data[1]:
        print("identical")
        return 0
    ends = [TERMINATOR_RE.findall(content) for content in data]
    if len(ends[0]) == len(ends[1]) and ends[0] != ends[1]:
        print(f"{left} {right}: the line terminators differ")
        return 1
    lines = [text.split("\n") for text in texts]
    if sorted(lines[0]) == sorted(lines[1]):
        print(f"{left} {right}: the order of the records differs")
        first_difference(*(enumerate(split, 1) for split in lines))
        return 1
    ours, theirs = (inversions.renumbered(text) for text in texts)
    if [line for _, line in ours] != [line for _, line in theirs]:
        print(f"{left} {right}: a record differs")
        first_difference(ours, theirs)
        return 1
    ours, theirs = ([(number, line) for number, line in sorted(renamed)
                     if not inversions.moved_by_numbers(split[number - 1])]
                    for renamed, split in zip((ours, theirs), lines))
    if [line for _, line in ours] != [line for _, line in theirs]:
        print(f"{left} {right}: the order of the records differs")
        first_difference(ours, theirs)
        return 1
    print("identical up to numbering")
    return UP_TO_NUMBERING


def first_difference(ours: Iterable[tuple[int, object]],
                     theirs: Iterable[tuple[int, object]]) -> None:
    """Print the first pair of OURS and THEIRS, lines (N, LINE) of the two
    sides in their order, whose LINEs differ, a side that has run out of
    lines "absent"."""
    pair = next(pair for pair in zip_longest(ours, theirs)
                if None in pair or pair[0][1] != pair[1][1])
    for label, line in zip(("left: ", "right:"), pair):
        shown = "absent" if line is None else f"line {line[0]}: {line[1]}"
        print(f"  {label} {shown}")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        prog="compare-inversions.py",
        description="Compare the inversion axioms of two problems or trees "
                    "of problems up to the numbering of variables and of "
                    "lifted symbols, or with --whole-file two whole "
                    "problems up to the numbers the translation mints.")
    parser.add_argument("--whole-file", action="store_true",
                        help="compare two whole problem files up to the "
                             "numbers the translation mints")
    parser.add_argument("left", type=Path, metavar="LEFT")
    parser.add_argument("right", type=Path, metavar="RIGHT")
    args = parser.parse_args(argv)
    problems = axioms = found = 0
    try:
        if args.whole_file:
            return whole_file(args.left, args.right)
        for shown, left, right in pairs(args.left, args.right):
            problems += 1
            if left is None or right is None:
                found += 1
                print(f"{shown}: only under {args.left if right is None else args.right}")
                continue
            result = inversions.compare(inversions.read_axioms(left), inversions.read_axioms(right))
            axioms += result.axioms
            for difference in result.differences:
                found += 1
                print(f"{shown}: {difference.name} differs")
                print(f"  left:  {side(difference.left)}")
                print(f"  right: {side(difference.right)}")
    except (OSError, LayoutError, inversions.InversionError) as error:
        print(f"compare-inversions.py: {error}", file=sys.stderr)
        return 2
    print(f"compared {problems} problems, {axioms} inversion axioms: {found} differences")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
