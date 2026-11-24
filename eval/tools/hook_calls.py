"""The hook calls ` hammer_hook "<prefix>" "<name>".` of a prepared corpus,
outside comments, as keep-hooks.py (whose description defines them) and the
paired runner read them."""

from __future__ import annotations

import re
from pathlib import Path

HOOK = re.compile(rb' hammer_hook "([^"\n]*)" "([^"\n]*)"\.')
HOOK_WORD = re.compile(rb"\bhammer_hook\b")
COMMENT_TOKEN = re.compile(rb'\(\*|\*\)|"')


class HookError(Exception):
    """A corpus without a hook, or a hammer_hook that is not a hook call
    outside comments; the message says where."""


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
                raise HookError(f"{path}:{line}: a hammer_hook in a comment or not of "
                                f'the form \' hammer_hook "<prefix>" "<name>".\'')
        hooks.extend((path, match) for match in matches)
    if not hooks:
        raise HookError("no hook in problems/**/*.v")
    return hooks


def name_of(match: re.Match) -> str:
    return match.group(2).decode()
