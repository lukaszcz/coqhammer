"""Counts of a TPTP problem as the plugin writes it (src/plugin/tptp_out.ml):
its annotated formulas, its symbols by arity and its lifted symbols.

A symbol is a functor or a constant of a formula's body: a lower word, such as
the writer's c<name>, t, p and happ, or a single-quoted atom.  A use of a
symbol followed by "(" has the number of arguments of that application as its
arity; any other use has arity 0.  Not symbols: the name and the role of a
formula (a quoted name such as '_HAMMER_GOAL' and a word such as axiom),
variables (upper words), $-prefixed words, which TPTP defines (such as $true
and $false), numbers and connectives.  A symbol used at two arities counts at
both.

The writer spells a Rocq name N as the constant "c" followed by N with every
"_" doubled and every byte other than a letter or a digit written as "_" and
two hex digits, and gives an application at n arguments the name N_$a<n> and
a type predicate the name N_$t.  A lifted symbol is a distinct name N, read
back so and without those suffixes, that begins with one of LIFTED_PREFIXES:
the fresh constants the translation mints for a lifted subterm.
"""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass

LIFTED_PREFIXES = (
    "$_type_", "$_lam_", "$_fix_", "$_case_", "$_let_", "$_cast_", "$_prop_",
)

_TOKEN_RE = re.compile(
    r"'(?:[^'\\]|\\.)*'"          # single-quoted atom
    r"|\"(?:[^\"\\]|\\.)*\""      # distinct object
    r"|%[^\n]*|/\*.*?\*/"         # comments
    r"|[A-Za-z0-9_$]+"            # words
    r"|[()\[\],]"                 # the punctuation that structures terms
    r"|[^\sA-Za-z0-9_$()\[\],'\"%]+",  # connectives
    re.S,
)
_ESCAPE_RE = re.compile(r"_(_|[0-9a-f]{2})")
_SUFFIX_RE = re.compile(r"_\$(?:a[0-9]+|t)$")


@dataclass
class ProblemStats:
    formulas: int
    lifted_symbols: int
    # arity -> number of distinct symbols used at that arity
    symbols_by_arity: dict[int, int]

    def symbols_by_arity_text(self) -> str:
        """The column symbols_by_arity: <arity>:<count> by increasing arity,
        separated by blanks; "-" for a problem without symbols."""
        return " ".join(
            f"{arity}:{count}" for arity, count in sorted(self.symbols_by_arity.items())
        ) or "-"


def rocq_name(symbol: str) -> str | None:
    """The Rocq name a writer's constant c<escaped> spells, without its
    arity or type-predicate suffix; None for any other symbol."""
    if not symbol.startswith("c"):
        return None
    name = _ESCAPE_RE.sub(
        lambda m: "_" if m.group(1) == "_" else chr(int(m.group(1), 16)), symbol[1:]
    )
    return _SUFFIX_RE.sub("", name)


def _is_symbol(token: str) -> bool:
    return token[0] == "'" or "a" <= token[0] <= "z"


def problem_stats(text: str) -> ProblemStats:
    tokens = [
        token for token in _TOKEN_RE.findall(text)
        if not token.startswith(("%", "/*"))
    ]
    uses: set[tuple[str, int]] = set()
    formulas = 0
    # One frame per open bracket: [symbol or None, arguments so far].  The
    # bottom frame is the annotated formula, whose third argument is its body.
    stack: list[list] = []
    i = 0
    n = len(tokens)
    while i < n:
        token = tokens[i]
        following = tokens[i + 1] if i + 1 < n else ""
        if token in ("(", "["):
            stack.append([None, 1])
        elif token == ",":
            if stack:
                stack[-1][1] += 1
        elif token in (")", "]"):
            if stack:
                symbol, arguments = stack.pop()
                if symbol is not None:
                    uses.add((symbol, arguments))
        elif not stack:
            if following == "(":
                formulas += 1
                stack.append([None, 1])
                i += 1
        elif stack[0][1] == 3 and _is_symbol(token):
            if following == "(":
                stack.append([token, 1])
                i += 1
            else:
                uses.add((token, 0))
        elif following == "(":
            stack.append([None, 1])
            i += 1
        i += 1
    by_arity: dict[int, int] = defaultdict(int)
    for _, arity in uses:
        by_arity[arity] += 1
    lifted = {
        name for name in (rocq_name(symbol) for symbol, _ in uses)
        if name is not None and name.startswith(LIFTED_PREFIXES)
    }
    return ProblemStats(formulas, len(lifted), dict(by_arity))
