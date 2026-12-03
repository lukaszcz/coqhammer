#!/usr/bin/env python3
"""The records of a problem the plugin writes (src/plugin/tptp_out.ml) whose
names begin with one of the given prefixes, in a form that depends neither
on the numbers the translation mints nor on the rest of the problem; or,
with --resolve, what problems lack to resolve those records.

Usage:
  canon-rules.py DUMP PREFIX...
  canon-rules.py --resolve PREFIX... -- DUMP...

A record is a line fof('NAME', ROLE, FORMULA). (inversions.RECORD_RE),
NAME read back as the name the writer escapes (escape_thm in tptp_out.ml:
"~q" a prime, "~t" a tilde, "~" and two hex digits another byte) as
decode_thm_name in provers.ml reads it, so that every name below, given
or looked up, is a Rocq name.  A lifted symbol is a constant whose Rocq
name (inversions.constant) begins with one of tptp_stats.LIFTED_PREFIXES;
its defining axioms are the records named S, S$<suffix> and $_def_S, S
its Rocq name without the writer's suffix.

Without --resolve, one line is printed for each record of DUMP whose name
begins with a PREFIX: "NAME: FORMULA", then " ;; DEF: FORMULA" for each
defining axiom of each lifted symbol that the record mentions, or that one
of those axioms mentions, in the order of first mention, the axioms of one
symbol by name, DEF the name of the axiom with S written "*".  Each formula
is read as the writer writes it and printed in a form that the encoding of
the rest of the problem does not decide: an atom p(c_$a<n>(...)) of an
applied constant is printed c_$a<n>(...), which the writer writes either
way as c_$a<n> is a term elsewhere in the problem or not, and a typing atom
c_$t(a1,...,ak,y) is printed t(y,c_$a<k>(a1,...,ak)), t(y,c) for k = 0,
which the writer writes either way as the typings of the problem apply c
to k arguments or not.  Then the variables of each formula are renamed
V1, V2, ... in the order of their first occurrence in it, and the minted
numbers of the constants of the line (inversions.MINTED_PREFIXES) #1,
#2, ... in the order of their first occurrence in the line, which its
formulas share (inversions.normal_form, which leaves the variables so
renamed as they are); NAME has its minted numbers, as the name
$_member_<n> of a bridge has, renamed #1, #2, ... apart.  The lines are
printed sorted, so two problems holding those records up to the numbers
the translation mints print the same.

With --resolve, the records of each DUMP whose names begin with a PREFIX
are resolved in that DUMP, and a line "DUMP: <what is lacking>" is printed
for each of these that fails:
  - every lifted symbol a record mentions, or the defining axioms of one
    mention, has a defining axiom;
  - every type that a record mentions as a term, outside the type of a
    typing atom (whose subterms are terms), has a bridge $_member_<n> in
    DUMP if it has one in any DUMP: a record whose formula is
    ![...,X]:(typing of X at T <=> ...), T matched at the terms of the
    record, its other variables standing for any term and its minted
    numbers for any;
  - every applied constant c_$a<n> of a record has the writer's arity axiom
    $adef_c_$a<n> in DUMP, unless c is a type with a typing predicate
    ($tdef_c) and n is the least number of arguments c has in the
    formulas of DUMP the writer did not make, which is when the writer
    writes none;
  - no symbol that a record uses as a predicate, the head of an atom other
    than p and t, occurs as a term in a formula of DUMP;
  - no name is given to two records of DUMP.

Exit status: 0, or 1 when --resolve prints a line, or 2 for a usage error,
a file that cannot be read or a record that cannot be parsed.
"""

from __future__ import annotations

import re
import sys
from functools import cache
from pathlib import Path

# The comparisons of eval/tools are those of the evaluation; this is their
# one path setup, for this file in tests/plugin of the source tree.
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "eval" / "tools"))

from inversions import (  # noqa: E402
    MINTED_PREFIXES, RECORD_RE, constant, minted_numbers, normal_form)
from tptp_stats import LIFTED_PREFIXES, TOKEN_RE  # noqa: E402

# The connectives of a formula, longest first, which TOKEN_RE reads as one
# token when they are adjacent, as in "]:~ (".
OPERATORS = ("<=>", "<~>", "=>", "~|", "~&", "!=", "!", "?", ":", "~", "&",
             "|", "=")
TYPING_SUFFIX = "___24t"   # the escape of _$t
ARITY_SUFFIX = "___24a"    # the escape of _$a
WRITER_PREFIXES = ("$adef_", "$tdef_")
MEMBER = "$_member_"
NAME_ESCAPE_RE = re.compile(r"~(q|t|[0-9a-f]{2})")
NAME_ESCAPES = {"q": "'", "t": "~"}


class ParseError(Exception):
    """A formula the writer does not write."""


def tokens(formula: str) -> list[str]:
    """The tokens of FORMULA, every run of connectives split into them."""
    found = []
    for token in TOKEN_RE.findall(formula):
        if token[0].isalnum() or token[0] in "_$()[],'\"":
            found.append(token)
            continue
        while token:
            operator = next((op for op in OPERATORS
                             if token.startswith(op)), None)
            if operator is None:
                raise ParseError(f"unknown connective {token}")
            found.append(operator)
            token = token[len(operator):]
    return found


def parse(formula: str) -> tuple:
    """The tree of FORMULA, of nodes ("quant", op, variables, body),
    ("bin", op, left, right), "=" among the ops, ("not", argument) and
    ("app", head, arguments), a word with no arguments among these."""
    words = tokens(formula)
    at = 0

    def take(expected: str | None = None) -> str:
        nonlocal at
        if at == len(words):
            raise ParseError("unexpected end")
        token = words[at]
        at += 1
        if expected is not None and token != expected:
            raise ParseError(f"{token} where {expected} is expected")
        return token

    def node() -> tuple:
        token = take()
        if token in ("!", "?"):
            take("[")
            variables = [take()]
            while take() == ",":
                variables.append(take())
            take(":")
            return ("quant", token, tuple(variables), node())
        if token == "~":
            return ("not", node())
        if token == "(":
            left = node()
            op = take()
            if op == ")":
                return left
            right = node()
            take(")")
            return ("bin", op, left, right)
        arguments = []
        if at < len(words) and words[at] == "(":
            take()
            arguments.append(node())
            while take() == ",":
                arguments.append(node())
        return ("app", token, tuple(arguments))

    tree = node()
    if at != len(words):
        raise ParseError(f"trailing {words[at]}")
    return tree


def is_constant(word: str) -> bool:
    return constant(word) is not None


def suffix(word: str) -> str:
    """The writer's suffix of the constant WORD, empty for another word."""
    written = constant(word)
    return written[1] if written is not None else ""


def canonical(tree: tuple, formula: bool = True) -> tuple:
    """TREE with its atoms p(c_$a<n>(...)) and c_$t(...) rewritten as the
    module docstring says; FORMULA tells whether TREE is a formula."""
    kind = tree[0]
    if kind == "quant":
        return (kind, tree[1], tree[2], canonical(tree[3]))
    if kind == "not":
        return (kind, canonical(tree[1]))
    if kind == "bin":
        sides = tree[1] != "="
        return (kind, tree[1], canonical(tree[2], sides),
                canonical(tree[3], sides))
    head, arguments = tree[1], tree[2]
    if formula and head == "p" and len(arguments) == 1:
        inner = arguments[0]
        if inner[0] == "app" and inner[2] and is_constant(inner[1]):
            return canonical(inner, False)
    if formula and suffix(head) == "_$t":
        base = head[:-len(TYPING_SUFFIX)]
        given = arguments[:-1]
        typed = ("app", base + ARITY_SUFFIX + str(len(given)) if given
                 else base, tuple(canonical(a, False) for a in given))
        return ("app", "t", (canonical(arguments[-1], False), typed))
    return ("app", head, tuple(canonical(a, False) for a in arguments))


def text(tree: tuple) -> str:
    kind = tree[0]
    if kind == "quant":
        return f"{tree[1]}[{','.join(tree[2])}]:{text(tree[3])}"
    if kind == "not":
        return f"~ ({text(tree[1])})"
    if kind == "bin":
        return f"({text(tree[2])} {tree[1]} {text(tree[3])})"
    if not tree[2]:
        return tree[1]
    return f"{tree[1]}({','.join(text(a) for a in tree[2])})"


def subtrees(tree: tuple):
    """The nodes of TREE, each with whether it is a formula, parents
    first."""
    pending = [(tree, True)]
    while pending:
        node, formula = pending.pop()
        yield node, formula
        kind = node[0]
        if kind == "quant":
            pending.append((node[3], True))
        elif kind == "not":
            pending.append((node[1], True))
        elif kind == "bin":
            sides = node[1] != "="
            pending += [(node[3], sides), (node[2], sides)]
        else:
            pending += [(a, False) for a in reversed(node[2])]


def lifted_symbols(tree: tuple) -> list[str]:
    """The Rocq names of the lifted symbols of TREE, each once, in order."""
    found: list[str] = []
    for node, _ in subtrees(tree):
        written = constant(node[1]) if node[0] == "app" else None
        if (written is not None and written[0].startswith(LIFTED_PREFIXES)
                and written[0] not in found):
            found.append(written[0])
    return found


def bound_renamed(tree: tuple) -> tuple:
    """TREE with its variables renamed V1, V2, ... in the order of their
    first occurrence in it."""
    names: dict[str, str] = {}

    def rename(word: str) -> str:
        if not word[0].isupper():
            return word
        return names.setdefault(word, f"V{len(names) + 1}")

    def renamed(node: tuple) -> tuple:
        kind = node[0]
        if kind == "quant":
            return (kind, node[1], tuple(map(rename, node[2])),
                    renamed(node[3]))
        if kind == "not":
            return (kind, renamed(node[1]))
        if kind == "bin":
            return (kind, node[1], renamed(node[2]), renamed(node[3]))
        return (kind, rename(node[1]), tuple(map(renamed, node[2])))

    return renamed(tree)


def record_name(written: str) -> str:
    """The name the writer escaped as the record name WRITTEN."""
    return NAME_ESCAPE_RE.sub(
        lambda m: NAME_ESCAPES.get(m.group(1)) or chr(int(m.group(1), 16)),
        written)


class Problem:
    """The records of a problem file, by name, in the order of the file;
    their formulas are parsed when they are asked for."""

    def __init__(self, path: str):
        self.path = path
        self.names: list[str] = []
        self.formulas: dict[str, tuple[int, str]] = {}
        self.trees: dict[str, tuple] = {}
        with open(path, encoding="utf-8") as problem:
            for number, line in enumerate(problem, 1):
                match = RECORD_RE.fullmatch(line.rstrip("\n"))
                if match is not None:
                    name = record_name(match.group(1))
                    self.names.append(name)
                    self.formulas.setdefault(name, (number, match.group(3)))

    def tree(self, name: str) -> tuple:
        if name not in self.trees:
            number, formula = self.formulas[name]
            try:
                self.trees[name] = parse(formula)
            except ParseError as error:
                raise ParseError(f"{self.path}:{number}: {error}") from None
        return self.trees[name]

    def selected(self, prefixes: list[str]) -> list[str]:
        return [name for name in dict.fromkeys(self.names)
                if name.startswith(tuple(prefixes))]

    def definitions(self, symbol: str) -> list[str]:
        return sorted(name for name in self.formulas
                      if name == symbol or name.startswith(symbol + "$")
                      or name == "$_def_" + symbol)

    def closure(self, name: str) -> list[str]:
        """The lifted symbols NAME mentions, or their definitions do."""
        symbols = lifted_symbols(self.tree(name))
        for symbol in symbols:
            for definition in self.definitions(symbol):
                symbols += [found for found in
                            lifted_symbols(self.tree(definition))
                            if found not in symbols]
        return symbols


def canonical_name(name: str) -> str:
    pieces, last = [], 0
    for number, (start, end) in enumerate(
            minted_numbers(name, MINTED_PREFIXES), 1):
        pieces += [name[last:start], f"#{number}"]
        last = end
    return "".join(pieces) + name[last:]


def canonical_line(problem: Problem, name: str) -> str:
    def formula(record: str) -> str:
        return text(bound_renamed(canonical(problem.tree(record))))

    line = formula(name)
    for symbol in problem.closure(name):
        for definition in problem.definitions(symbol):
            tag = definition.replace(symbol, "*", 1)
            line += f" ;; {tag}: {formula(definition)}"
    return f"{canonical_name(name)}: {normal_form(line)}"


@cache
def head_key(word: str) -> str:
    """WORD with the minted numbers of the constant it is erased."""
    written = constant(word)
    if written is None:
        return word
    name, end = written
    for start, stop in reversed(minted_numbers(name, MINTED_PREFIXES)):
        name = name[:start] + "#" + name[stop:]
    return name + end


def matches(pattern: tuple, term: tuple, holes: tuple[str, ...],
            bound: dict[str, tuple]) -> bool:
    """Whether TERM is PATTERN with its variables HOLES replaced, as BOUND
    extends, and its minted numbers renamed."""
    if pattern[0] == "app" and pattern[1] in holes:
        return bound.setdefault(pattern[1], term) == term
    if pattern[0] != "app" or term[0] != "app":
        return pattern == term
    return (head_key(pattern[1]) == head_key(term[1])
            and len(pattern[2]) == len(term[2])
            and all(matches(p, t, holes, bound)
                    for p, t in zip(pattern[2], term[2])))


def bridges(problem: Problem) -> list[tuple[tuple, tuple[str, ...]]]:
    """The types of the bridges of PROBLEM, each with its free variables."""
    found = []
    for name in problem.formulas:
        if not name.startswith(MEMBER):
            continue
        tree = canonical(problem.tree(name))
        if tree[0] == "quant" and tree[3][0] == "bin" and tree[3][1] == "<=>":
            typing = tree[3][2]
            if typing[0] == "app" and typing[1] == "t":
                found.append((typing[2][1], tree[2][:-1]))
                continue
        raise ParseError(f"{problem.path}: {name} is not a bridge")
    return found


def terms(tree: tuple, formula: bool = True):
    """The terms of TREE, a formula if FORMULA, outside the types of its
    typing atoms, whose subterms are terms."""
    kind = tree[0]
    if kind == "quant":
        yield from terms(tree[3])
    elif kind == "not":
        yield from terms(tree[1])
    elif kind == "bin":
        sides = tree[1] != "="
        yield from terms(tree[2], sides)
        yield from terms(tree[3], sides)
    else:
        if not formula:
            yield tree
        arguments = tree[2]
        if formula and tree[1] == "t" and len(arguments) == 2:
            arguments = (arguments[0], *arguments[1][2])
        for argument in arguments:
            yield from terms(argument, False)


def least_arities(problem: Problem) -> dict[str, int]:
    """The least number of arguments of each constant in the formulas of
    PROBLEM the writer did not make, a type at its typing predicate counted
    at the arguments of its type."""
    typing = {name[len("$tdef_"):]: len(problem.tree(name)[2]) - 1
              for name in problem.formulas if name.startswith("$tdef_")}
    least: dict[str, int] = {}
    for name in problem.formulas:
        if name.startswith(WRITER_PREFIXES):
            continue
        for node, _ in subtrees(problem.tree(name)):
            written = constant(node[1]) if node[0] == "app" else None
            if written is None:
                continue
            rocq, end = written
            if end == "_$t":
                count = typing.get(rocq, len(node[2]) - 1)
            elif end:
                count = int(end[len("_$a"):])
            else:
                count = 0
            least[rocq] = min(least.get(rocq, count), count)
    return least


def unresolved(problem: Problem, prefixes: list[str],
               known: list[tuple[tuple, tuple[str, ...]]]) -> list[str]:
    """What PROBLEM lacks to resolve its records whose names begin with one
    of PREFIXES, KNOWN the types of the bridges of all the problems."""
    lacking = []
    names = problem.selected(prefixes)
    for name in names:
        for symbol in problem.closure(name):
            if not problem.definitions(symbol):
                lacking.append(f"{name}: no defining axiom of {symbol}")
    present = bridges(problem)
    for name in names:
        for term in terms(canonical(problem.tree(name))):
            if (any(matches(t, term, holes, {}) for t, holes in known)
                    and not any(matches(t, term, holes, {})
                                for t, holes in present)):
                lacking.append(f"{name}: no bridge of {text(term)}")
    typings = {name[len("$tdef_"):] for name in problem.formulas
               if name.startswith("$tdef_")}
    least = least_arities(problem)
    predicates = set()
    for name in names:
        for node, formula in subtrees(problem.tree(name)):
            if node[0] != "app":
                continue
            if formula and node[1] not in ("p", "t"):
                predicates.add(node[1])
            written = constant(node[1])
            if written is None or not written[1].startswith("_$a"):
                continue
            rocq, end = written
            arity = int(end[len("_$a"):])
            if f"$adef_{rocq}{end}" not in problem.formulas and not (
                    rocq in typings and least.get(rocq) == arity):
                lacking.append(f"{name}: no arity axiom of {rocq}{end}")
    for name in problem.formulas:
        for node, formula in subtrees(problem.tree(name)):
            if not formula and node[0] == "app" and node[1] in predicates:
                lacking.append(f"{name}: the predicate {node[1]} as a term")
    seen = set()
    for name in problem.names:
        if name in seen:
            lacking.append(f"{name}: the name of two records")
        seen.add(name)
    return [f"{problem.path}: {line}" for line in dict.fromkeys(lacking)]


def main(arguments: list[str]) -> int:
    # A formula nests a binary connective in the next, as the disjunction
    # of the constructors of an enumeration of hundreds; the readers recur
    # on that nesting.
    sys.setrecursionlimit(100000)
    resolve = arguments[:1] == ["--resolve"]
    if resolve:
        at = arguments.index("--") if "--" in arguments else 0
        prefixes, paths = arguments[1:at], arguments[at + 1:]
    else:
        prefixes, paths = arguments[1:], arguments[:1]
    if not (prefixes and paths):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    try:
        if resolve:
            known = list(dict.fromkeys(
                bridge for path in paths for bridge in bridges(Problem(path))))
            lacking = [line for path in paths
                       for line in unresolved(Problem(path), prefixes, known)]
            print("\n".join(lacking), end="\n" if lacking else "")
            return 1 if lacking else 0
        problem = Problem(paths[0])
        lines = sorted(canonical_line(problem, name)
                       for name in problem.selected(prefixes))
    except (OSError, UnicodeDecodeError, ParseError) as error:
        print(f"canon-rules.py: {error}", file=sys.stderr)
        return 2
    print("\n".join(lines), end="\n" if lines else "")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
