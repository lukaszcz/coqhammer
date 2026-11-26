"""The records of a problem the plugin writes (src/plugin/tptp_out.ml), its
inversion axioms, and their comparison up to the numbering of variables and
of the symbols the translation mints.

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

The tokens of a formula are those of tptp_stats (its _TOKEN_RE); the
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
and not a formula a prover reads."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from paired_layout import read_text
from tptp_stats import _TOKEN_RE, LIFTED_PREFIXES, rocq_name

INVERSION_PREFIX = "$_inversion_"
# A record of a problem the plugin writes: one line, the name a quoted atom.
RECORD_RE = re.compile(r"fof\('([^']*)', (axiom|conjecture), (.*)\)\.")
INVERSION_START = f"fof('{INVERSION_PREFIX}"
FIX = "$_fix_"
LET = "$_let_"
MINTED_PREFIXES = (*LIFTED_PREFIXES, "$_member_", "unsupported__")
REFRESHED = "var_"
_LEADING_RE = re.compile(r"[0-9]+")
_TRAILING_RE = re.compile(r"[0-9]+$")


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


def minted_numbers(name: str) -> list[tuple[int, int]]:
    """The spans of the minted numbers of the Rocq name NAME, in its
    order; none when NAME is not of a minted form."""
    prefix = next((prefix for prefix in MINTED_PREFIXES if name.startswith(prefix)), None)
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


def normal_form(formula: str) -> str:
    """FORMULA with its variables and minted numbers renamed in the order of
    their first occurrence."""
    variables: dict[str, str] = {}
    numbers: dict[str, str] = {}

    def rename(match: re.Match) -> str:
        token = match.group()
        if token[0].isupper():
            return variables.setdefault(token, f"V{len(variables) + 1}")
        if (written := constant(token)) is not None and (spans := minted_numbers(written[0])):
            name, suffix = written
            pieces, last = [], 0
            for start, end in spans:
                pieces += [name[last:start], numbers.setdefault(name[start:end], f"#{len(numbers) + 1}")]
                last = end
            return "".join(pieces) + name[last:] + suffix
        return token

    return _TOKEN_RE.sub(rename, formula)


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
