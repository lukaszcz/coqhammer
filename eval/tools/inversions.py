"""The records of a problem the plugin writes (src/plugin/tptp_out.ml), its
inversion axioms, and their comparison up to the numbering of variables and
of the symbols the translation mints; and the comparison of whole problems
up to the numbers the translation mints.

A record is one line fof('NAME', ROLE, FORMULA). with ROLE axiom or
conjecture (RECORD_RE).  An inversion axiom is a record of role axiom whose
NAME begins with $_inversion_; a line that begins as one and is not such a
record, wrapped or with trailing blanks, is an InversionError.

The translation (src/plugin/coq_transl.ml, coq_convert.ml) mints a number
with unique_id for each constant of these forms, written here as the Rocq
name that the writer's constant spells (tptp_stats.rocq_name), N a minted
number:

  $_type_N                        a lifted type;
  $_type_<constant>_N             the lifted type of a constant, minted only
                                  with opt_type_optimization (false in
                                  coq_transl_opts.ml); a number minted in
                                  <constant> itself is read as part of a name;
  $_lam_N, $_prop_N, $_cast_N     a lifted lambda, proposition, cast;
  $_case_<ind>$N                  a lifted match on the inductive <ind>;
  $_fix_N_<binder>                a function of a lifted fixpoint;
  $_let_<binder>_N                a lifted let;
  $_member_N                      the predicate of a membership bridge;
  unsupported__N                  the placeholder of an unsupported term.

The prefixes of all but the last two are tptp_stats.LIFTED_PREFIXES, by
which problems.tsv counts the lifted symbols of a problem; the last two are
minted too but not counted there.  A binder is the name of a Rocq binder as
the translation spells it: <k>_<ident> for a binder at depth k,
v_CANONICAL_<k> for one of a hash-consed term, or var_<binder>_N, a binder
renamed by refresh_varname, whose N is minted too.  Every other run of
digits is part of a name: of a constant, of an inductive, the depth k of a
binder or the index k of a canonical one.

The tokens of a formula are those of tptp_stats (its TOKEN_RE); the
normal form of a formula has every variable (an upper word) renamed V1,
V2, ... in the order of its first occurrence, and every minted number of a
constant renamed #1, #2, ... in the same way, one name per number.  So two
records are equal up to numbering when one is the other with its variables
renamed one to one and its minted numbers renamed one to one, each within
the record: the same number in two records may stand for two symbols, since
the translations compared mint different numbers.  The comparison reads no
definition: two different lifted types, or any two lifted symbols of one
form, at the same position compare equal.  A variable bound twice under one
name is one variable of the renaming, so two records that bind their
variables otherwise alike but reuse names differently compare unequal.  The
normal form spells a constant with a minted number decoded, with the
writer's arity or type-predicate suffix, so it is a key for the comparison
and not a formula a prover reads.

A whole problem (renumbered) holds minted numbers in three more places.  In
the names of the variables X<N>, the subject of an inverse, var_N, a fresh
variable, and var_<binder>_N, a refreshed binder; a variable is the escape
of a constant after "V" (tptp_stats.rocq_name), and every other variable,
<k>_<ident>, v_CANONICAL_<k> or the writer's $X<k> and $Y, holds none.  In
the record names $_link_N, a link equation, and $_arrow_N, the unfolding of
an arrow type, which name no symbol (NAME_PREFIXES).  And in a record name
that holds a minted name, such as $_type_N, $tdef_$_type_N, $_lam_N$term,
$adef_$_prop_N_$a<n> or $_case_<ind>$N$<constructor>: the minted name
begins at a prefix of NAME_PREFIXES and ends at the first $ after it, after
its number for $_case_, the "_" before an arity suffix _$a<n> left out; the
$ of an anonymous binder, <k>_$Anonymous in $_let_<binder>_N or
$_fix_N_<binder>, ends none.  Its numbers are those of the constant it
names.

Since the translation mints each number once in a problem, the renumbering
is one renaming for the whole problem.  A line is read as its minted
numbers, each the run of digits of the line that spells it, and the text
around them, every other byte kept (Line); it is compared as these, so no
text of a line stands for a number.  Every minted number is renamed #1, #2,
... in the order of its first occurrence over a canonical order of the
lines, the same number the same name wherever it occurs.  The writer sorts
the records by name, so by their minted numbers too, and the canonical order
is computed from where each number occurs instead, without its digits: every
number starts in one class; a round gives each number the class of its
places, each the form of a line it occurs in, with every number written as
its class, and its position among the numbers of that line; the rounds stop
when a round splits no class.  The places of a round determine those of the
round before, so a round only splits the classes of the round before.  The
lines are then in the order of their forms with every number written as its
class; lines of one such form are renamed in their order in the problem,
then sorted renamed.  So two problems whose renamed lines are equal hold the
same lines up to a renaming of their minted numbers, one to one in the whole
problem.  The converse can fail where the classes leave lines of one form
that are not symmetric, which the order of the problem then decides.

The writer sorts the axioms by name (Coqterms.compose_axioms), then the
definitions $adef_ and then $tdef_ by name too (tptp_out.ml), and writes
the conjecture last, so a renaming can move a record only when its name
holds a minted number (moved_by_numbers).  The comparison of whole
problems (compare-inversions.py --whole-file) requires every other line,
renamed, to stand in the same order in both problems."""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from paired_layout import read_text
from tptp_stats import ESCAPE_RE, TOKEN_RE, LIFTED_PREFIXES, rocq_name

INVERSION_PREFIX = "$_inversion_"
# A record of a problem the plugin writes: one line, the name a quoted atom.
RECORD_RE = re.compile(r"fof\('([^']*)', (axiom|conjecture), (.*)\)\.")
INVERSION_START = f"fof('{INVERSION_PREFIX}"
FIX = "$_fix_"
LET = "$_let_"
MINTED_PREFIXES = (*LIFTED_PREFIXES, "$_member_", "unsupported__")
CASE = "$_case_"
NAME_PREFIXES = (*MINTED_PREFIXES, "$_link_", "$_arrow_")
REFRESHED = "var_"
_LEADING_RE = re.compile(r"[0-9]+")
_TRAILING_RE = re.compile(r"[0-9]+$")
_SUBJECT_RE = re.compile(r"X[0-9]+")
_NAME_PREFIX_RE = re.compile("|".join(map(re.escape, NAME_PREFIXES)))
_CASE_NUMBER_RE = re.compile(r"[^$]*\$[0-9]+")
_NAME_END_RE = re.compile(r"\$(?!Anonymous)")


class InversionError(Exception):
    """A line of a problem that begins as an inversion axiom and is not one
    record, in one line."""


def inversion_axioms(text: str) -> dict[str, list[str]]:
    """The formulas of the inversion axioms of the problem TEXT, by name, in
    the order of the problem; a name the problem gives twice has two."""
    found: dict[str, list[str]] = {}
    for number, line in enumerate(text.splitlines(), 1):
        if not line.startswith(INVERSION_START):
            continue
        match = RECORD_RE.fullmatch(line)
        if match is None or match.group(2) != "axiom":
            raise InversionError(f"line {number} is not a one-line inversion axiom: {line[:80]}")
        found.setdefault(match.group(1), []).append(match.group(3))
    return found


def read_axioms(path: Path) -> dict[str, list[str]]:
    """The inversion axioms of the problem file PATH (inversion_axioms):
    paired_layout.LayoutError for a file that cannot be read as UTF-8 text,
    InversionError naming PATH for a line that is not one record."""
    try:
        return inversion_axioms(read_text(path))
    except InversionError as error:
        raise InversionError(f"{path}: {error}") from None


def constant(token: str) -> tuple[str, str] | None:
    """(N, S) for a writer's constant TOKEN: the Rocq name N it spells
    (tptp_stats.rocq_name) and the arity or type-predicate suffix S that
    rocq_name removes, empty without one; None for any other token.  With an
    escaped "_" appended to TOKEN, the name read ends in "_" and keeps S."""
    name = rocq_name(token)
    if name is None:
        return None
    return name, rocq_name(token + "__")[len(name):-1]


def binder_numbers(binder: str, offset: int) -> list[tuple[int, int]]:
    """The spans, shifted by OFFSET and in their order, of the numbers that
    refresh_varname minted in BINDER: one per var_ that renames it."""
    spans = []
    start, end = 0, len(binder)
    while binder.startswith(REFRESHED, start):
        match = _TRAILING_RE.search(binder, start + len(REFRESHED), end)
        if match is None:
            break
        spans.append((offset + match.start(), offset + match.end()))
        start, end = start + len(REFRESHED), match.start() - 1
    return spans[::-1]


def minted_numbers(name: str,
                   prefixes: tuple[str, ...] = MINTED_PREFIXES
                   ) -> list[tuple[int, int]]:
    """The spans of the minted numbers of the Rocq name NAME, in its
    order; none when NAME begins with none of PREFIXES."""
    prefix = next((prefix for prefix in prefixes
                   if name.startswith(prefix)), None)
    if prefix is None:
        return []
    at = len(prefix)
    if prefix == FIX:
        match = _LEADING_RE.match(name, at)
        if match is None:
            return []
        return [match.span(), *binder_numbers(name[match.end() + 1:], match.end() + 1)]
    match = _TRAILING_RE.search(name, at)
    if match is None:
        return []
    if prefix == LET:
        return [*binder_numbers(name[at:match.start() - 1], at), match.span()]
    return [match.span()]


def variable_name(token: str) -> str:
    """The name the writer's variable TOKEN spells: its escape after "V"
    read as a constant's (tptp_stats.rocq_name), with nothing removed."""
    return rocq_name(f"c{token[1:]}__")[:-1]


def variable_numbers(name: str) -> list[tuple[int, int]]:
    """The spans of the minted numbers of the variable name NAME: the
    number of a subject X<N>, or those of a refreshed binder."""
    if _SUBJECT_RE.fullmatch(name):
        return [(1, len(name))]
    return binder_numbers(name, 0)


def name_numbers(name: str) -> list[tuple[int, int]]:
    """The spans of the minted numbers of the record name NAME, in its
    order: of each minted name it holds, read as the module docstring
    says."""
    spans: list[tuple[int, int]] = []
    at = 0
    while (match := _NAME_PREFIX_RE.search(name, at)) is not None:
        stop = match.end()
        if match.group() == CASE and (
                number := _CASE_NUMBER_RE.match(name, stop)) is not None:
            stop = number.end()
        end = _NAME_END_RE.search(name, stop)
        if end is None:
            stop = len(name)
        else:
            stop = end.start()
            if name[stop - 1] == "_":
                stop -= 1
        start = match.start()
        spans += [(start + first, start + last) for first, last
                  in minted_numbers(name[start:stop], NAME_PREFIXES)]
        at = max(stop, match.end())
    return spans


def numbering() -> Callable[[str], str]:
    """A renaming of minted numbers: #1, #2, ... in the order in which it
    is asked for them, the same name for a number asked for again."""
    numbers: dict[str, str] = {}
    return lambda number: numbers.setdefault(number, f"#{len(numbers) + 1}")


def normal_form(formula: str) -> str:
    """FORMULA with its variables and minted numbers renamed in the order of
    their first occurrence."""
    variables: dict[str, str] = {}
    rename_number = numbering()

    def rename(match: re.Match) -> str:
        token = match.group()
        if token[0].isupper():
            return variables.setdefault(token, f"V{len(variables) + 1}")
        if (written := constant(token)) is not None and (spans := minted_numbers(written[0])):
            name, suffix = written
            pieces, last = [], 0
            for start, end in spans:
                pieces += [name[last:start], rename_number(name[start:end])]
                last = end
            return "".join(pieces) + name[last:] + suffix
        return token

    return TOKEN_RE.sub(rename, formula)


def escape_starts(escaped: str) -> list[int]:
    """The index in ESCAPED at which each character that
    tptp_stats.rocq_name reads from it begins, then len(ESCAPED)."""
    starts, at = [], 0
    for match in ESCAPE_RE.finditer(escaped):
        starts += [*range(at, match.start()), match.start()]
        at = match.end()
    return starts + list(range(at, len(escaped) + 1))


def token_numbers(token: str) -> list[tuple[int, int]]:
    """The spans in TOKEN, a token of a problem, of its minted numbers, in
    its order: those of a record name (name_numbers), or those of the name
    that a variable (variable_numbers) or a constant (minted_numbers)
    spells, where TOKEN spells them in digits."""
    if token[0] == "'":
        return [(start + 1, end + 1)
                for start, end in name_numbers(token[1:-1])]
    if token[0].isupper():
        name = variable_name(token)
        spans = variable_numbers(name)
    elif (written := constant(token)) is not None:
        name = written[0]
        spans = minted_numbers(name)
    else:
        return []
    if not spans:
        return spans
    starts = escape_starts(token[1:])
    return [(starts[start] + 1, starts[end] + 1) for start, end in spans
            if token[starts[start] + 1:starts[end] + 1] == name[start:end]]


@dataclass(frozen=True, order=True)
class Line:
    """A line of a problem split at its minted numbers: the text before
    each number, the text after the last, and the numbers in their order.
    Compared as such, so the text of a line never stands for a number."""

    pieces: tuple[str, ...]
    numbers: tuple[str, ...]

    def renamed(self, rename: Callable[[str], str]) -> Line:
        """The line with its numbers renamed by RENAME."""
        return Line(self.pieces, tuple(map(rename, self.numbers)))

    def __str__(self) -> str:
        return "".join(piece + number for piece, number
                       in zip(self.pieces, self.numbers)) + self.pieces[-1]


def read_line(line: str) -> Line:
    """The line LINE of a problem split at its minted numbers."""
    pieces, numbers, at = [], [], 0
    for match in TOKEN_RE.finditer(line):
        for start, end in token_numbers(match.group()):
            start, end = match.start() + start, match.start() + end
            pieces.append(line[at:start])
            numbers.append(line[start:end])
            at = end
    pieces.append(line[at:])
    return Line(tuple(pieces), tuple(numbers))


def moved_by_numbers(line: str) -> bool:
    """Whether LINE is a record whose name holds a minted number: the only
    lines a renaming can move, since the writer sorts the records by
    name."""
    match = RECORD_RE.match(line)
    return match is not None and bool(name_numbers(match.group(1)))


def ranks(keys: list) -> list[int]:
    """The rank of each of KEYS among their distinct values, sorted."""
    order = {key: rank for rank, key in enumerate(sorted(set(keys)))}
    return [order[key] for key in keys]


def classes(lines: list[Line]) -> dict[str, str]:
    """The class of each minted number of LINES, as the module docstring
    says, written #<k>."""
    numbers = sorted({number for line in lines for number in line.numbers})
    found = dict.fromkeys(numbers, "#0")
    while True:
        forms = ranks([line.renamed(found.__getitem__) for line in lines])
        places: dict[str, list[tuple[int, int]]] = {
            number: [] for number in numbers}
        for line, form in zip(lines, forms):
            for position, number in enumerate(line.numbers):
                places[number].append((form, position))
        refined = dict(zip(numbers, (f"#{rank}" for rank in ranks(
            [tuple(sorted(places[number])) for number in numbers]))))
        if len(set(refined.values())) == len(set(found.values())):
            return found
        found = refined


def renumbered(text: str) -> list[tuple[int, Line]]:
    """The lines of the problem TEXT, each record one line and the text
    after its last newline one more, as (its number, the line renamed), in
    the order and with the renaming of the module docstring."""
    lines = [read_line(line) for line in text.split("\n")]
    found = classes(lines)
    forms = [line.renamed(found.__getitem__) for line in lines]
    rename = numbering()
    named = [(forms[index], lines[index].renamed(rename), index + 1)
             for index in sorted(range(len(lines)), key=forms.__getitem__)]
    return [(number, line) for _, line, number in sorted(named)]


@dataclass(frozen=True)
class Difference:
    """An inversion axiom NAME whose normal forms differ between the two
    problems compared, LEFT and RIGHT: each side's, in the order of its
    problem, empty on a side without it.  A name a problem gives twice is
    compared as the sequence of its records."""

    name: str
    left: tuple[str, ...]
    right: tuple[str, ...]


@dataclass(frozen=True)
class Comparison:
    axioms: int
    differences: list[Difference]


def compare(left: dict[str, list[str]], right: dict[str, list[str]]) -> Comparison:
    """The inversion axioms LEFT and RIGHT of two problems (inversion_axioms)
    compared by name and normal form: the number of names either has, and
    the names whose normal forms differ or that one side lacks, sorted."""
    names = sorted(left.keys() | right.keys())
    differences = []
    for name in names:
        before = tuple(map(normal_form, left.get(name, ())))
        after = tuple(map(normal_form, right.get(name, ())))
        if before != after:
            differences.append(Difference(name, before, after))
    return Comparison(len(names), differences)
