#!/usr/bin/env python3
"""Reduce a prepared corpus to the goals of a list, or draw such a list.

Run in eval/ after prepare-corpus.sh.  A goal is a hook call
` hammer_hook "<prefix>" "<name>".` in problems/**/*.v, as mkhooks.sh writes
it after `Proof.` and as the committed corpora hold it, and it is known by
its name: the hook writes its problem and its outputs under that name.  Two
hooks of a corpus can carry the same name (coqnames names a proof after the
last statement it recognised), and they would overwrite each other's files.
So the goal of a name is its first hook, in the byte order of the file paths
and then in the order of the file; every later hook with that name is never
a goal.

Every occurrence of the word hammer_hook in the corpus must be such a call,
outside comments.  mkhooks.sh removes the comments of a library before it
places the hooks, but a committed corpus is copied as it is, comments and
all, and a hook in a comment is not run.

With LIST, the call deletes every hook that is not the goal of a name of the
list: the text ` hammer_hook "<prefix>" "<name>".`, from the blank before it
to its final dot, and nothing else.  On a hook that mkhooks.sh inserted this
leaves the line as it was before the hook was placed.  LIST holds one name
per line; each line is stripped of surrounding blanks, and empty lines and
lines that begin with `#` are ignored.  Run on a corpus it has reduced
already, the call changes nothing.  It prints how many hooks it kept and
deleted.

With --sample, nothing is changed: the call draws N goals and prints their
names, sorted, one per line.  The hooks are listed in the byte order of the
file paths and then in the order of each file, shuffled by Python's
random.Random(S), and taken in that order, skipping a hook whose file has C
goals already and a hook whose name was drawn already, until N are drawn.
The draw depends only on the files' contents and paths.  It shuffles the
hooks, not the goals: a name with k hooks has k chances, and a drawn name
counts against the cap of the file of the hook the walk reached, which need
not be the file of its goal.  The frozen lists were drawn so, and their
draw commands reproduce them only as long as the shuffled population and the
walk stay as they are.

The call fails, changing nothing and printing why on one line of stderr,
when there is no problems/ directory or no hook in it; when a hammer_hook is
in a comment or not of the form above; when LIST cannot be read, names no
goal, has a name with a blank in it, names a name twice or a name that has
no hook; and when fewer than N goals can be drawn under the cap.

Exit status: 0 on success, 1 on a failure, 2 on a usage error.
"""

import argparse
import glob
import random
import re
import sys
from collections import Counter
from pathlib import Path
from typing import NoReturn

HOOK = re.compile(rb' hammer_hook "([^"\n]*)" "([^"\n]*)"\.')
HOOK_WORD = re.compile(rb"\bhammer_hook\b")
COMMENT_TOKEN = re.compile(rb'\(\*|\*\)|"')


def fail(message: str) -> NoReturn:
    sys.exit(f"keep-hooks.py: {message}")


def corpus_files() -> list[str]:
    if not Path("problems").is_dir():
        fail("no problems/ directory: run in eval/ after prepare-corpus.sh")
    return sorted(glob.glob("problems/**/*.v", recursive=True))


def comments(text: bytes) -> list[tuple[int, int]]:
    """The comments of TEXT as (start, end) offsets, read as Rocq reads them:
    comments nest, and a string, in a comment or out of one, hides `(*` and
    `*)`."""
    spans, depth, in_string, start = [], 0, False, 0
    for token in COMMENT_TOKEN.finditer(text):
        kind = token.group()
        if kind == b'"':
            in_string = not in_string
        elif in_string:
            continue
        elif kind == b"(*":
            if depth == 0:
                start = token.start()
            depth += 1
        elif depth > 0:
            depth -= 1
            if depth == 0:
                spans.append((start, token.end()))
    if depth > 0:
        spans.append((start, len(text)))
    return spans


def read_hooks(files: list[str]) -> list[tuple[str, re.Match]]:
    """Every hook of FILES, in order, as (file, match on the file's bytes)."""
    hooks = []
    for path in files:
        text = Path(path).read_bytes()
        matches = list(HOOK.finditer(text))
        words = {match.start() + 1 for match in matches}
        spans = comments(text)
        for word in HOOK_WORD.finditer(text):
            offset = word.start()
            if offset not in words or any(s <= offset < e for s, e in spans):
                line = text.count(b"\n", 0, offset) + 1
                fail(f"{path}:{line}: a hammer_hook in a comment or not of "
                     f'the form \' hammer_hook "<prefix>" "<name>".\'')
        hooks.extend((path, match) for match in matches)
    if not hooks:
        fail("no hook in problems/**/*.v")
    return hooks


def name_of(match: re.Match) -> str:
    return match.group(2).decode()


def goals(hooks: list[tuple[str, re.Match]]) -> set[tuple[str, int]]:
    """The first hook of each name, as (file, offset)."""
    seen, first = set(), set()
    for path, match in hooks:
        if name_of(match) not in seen:
            seen.add(name_of(match))
            first.add((path, match.start()))
    return first


def read_list(path: str) -> list[str]:
    try:
        lines = Path(path).read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeDecodeError) as error:
        fail(f"cannot read {path}: {error}")
    names = []
    for number, line in enumerate(lines, 1):
        name = line.strip()
        if not name or name.startswith("#"):
            continue
        if re.search(r"\s", name):
            fail(f"{path}:{number}: a name with a blank in it: {name}")
        names.append(name)
    if not names:
        fail(f"{path} names no goal")
    return names


def keep(list_path: str) -> None:
    listed = read_list(list_path)
    repeated = sorted(name for name, n in Counter(listed).items() if n > 1)
    if repeated:
        fail(f"{list_path} names these more than once: " + " ".join(repeated))
    files = corpus_files()
    hooks = read_hooks(files)
    present = {name_of(match) for _, match in hooks}
    missing = sorted(set(listed) - present)
    if missing:
        fail(f"no hook for {len(missing)} listed name(s): " + " ".join(missing))
    wanted = set(listed)
    first = goals(hooks)
    deleted = 0
    for path in files:
        text = Path(path).read_bytes()

        def reduce(match: re.Match) -> bytes:
            nonlocal deleted
            if (path, match.start()) in first and name_of(match) in wanted:
                return match.group(0)
            deleted += 1
            return b""

        reduced = HOOK.sub(reduce, text)
        if reduced != text:
            Path(path).write_bytes(reduced)
    print(f"kept {len(hooks) - deleted} of {len(hooks)} hooks, deleted {deleted}")


def draw(target: int, cap: int, seed: int) -> None:
    hooks = read_hooks(corpus_files())
    order = [(path, name_of(match)) for path, match in hooks]
    random.Random(seed).shuffle(order)
    drawn, per_file = set(), {}
    for path, name in order:
        if len(drawn) >= target:
            break
        if per_file.get(path, 0) >= cap or name in drawn:
            continue
        drawn.add(name)
        per_file[path] = per_file.get(path, 0) + 1
    if len(drawn) < target:
        fail(f"{target} goals asked, but only {len(drawn)} can be drawn "
             f"under a cap of {cap} per file")
    for name in sorted(drawn):
        print(name)
    print(f"drew {len(drawn)} of {len(hooks)} hooks in {len(per_file)} files",
          file=sys.stderr)


def positive(value: str) -> int:
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError(f"not a positive number: {value}")
    return number


def main() -> None:
    parser = argparse.ArgumentParser(
        usage="%(prog)s LIST\n       %(prog)s --sample N --cap C --seed S",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("list", nargs="?", metavar="LIST")
    parser.add_argument("--sample", type=positive, metavar="N")
    parser.add_argument("--cap", type=positive, metavar="C")
    parser.add_argument("--seed", type=int, metavar="S")
    args = parser.parse_args()
    drawing = (args.sample, args.cap, args.seed)
    if args.list is not None:
        if drawing != (None, None, None):
            parser.error("give either LIST or --sample, --cap and --seed")
        keep(args.list)
    elif None in drawing:
        parser.error("give LIST, or all of --sample, --cap and --seed")
    else:
        draw(*drawing)


if __name__ == "__main__":
    main()
