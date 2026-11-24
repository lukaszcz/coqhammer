#!/usr/bin/env python3
"""keep-hooks.py on a small hooked corpus: the hooks it keeps and deletes,
the bytes it leaves, its failures, and the draw of a list."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "eval" / "tools" / "keep-hooks.py"


def hook(name: str) -> str:
    return f' hammer_hook "M" "{name}".'


# Each source with its hooks; a hook is written where mkhooks.sh puts it,
# after `Proof.`, except in c.v, which has one on a line of its own as the
# committed corpora do.  b.v has a second hook named b1, as coqnames writes
# for a proof whose statement it did not recognise.
SOURCES = {
    "a/a.v": "Lemma a1 : True.\nProof.{a1} exact I. Qed.\n"
             "Lemma a2 : True.\nProof.{a2}\nexact I.\nQed.\n"
             "Lemma a3 : True.\nProof.{a3} exact I. Qed.\n",
    "b.v": "Lemma b1 : True.\nProof.{b1} exact I. Qed.\n"
           "#[global] Instance b1' : True.\nProof.{b1dup} exact I. Qed.\n",
    "c.v": "Lemma c1 : True.\nProof.\n {c1}\n  exact I.\nQed.\n",
    "d.v": "Lemma d1 : True.\nProof. exact I. Qed.\n",
}
NAMES = {"a1": "a1", "a2": "a2", "a3": "a3", "b1": "b1", "b1dup": "b1", "c1": "c1"}


def source(path: str, kept: set[str]) -> bytes:
    """The text of PATH with the hooks of KEPT (keys of NAMES) in place."""
    fields = {key: hook(NAMES[key]) if key in kept else "" for key in NAMES}
    return SOURCES[path].format(**fields).encode()


class KeepHooksTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        for path in SOURCES:
            target = self.dir / "problems" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source(path, set(NAMES)))

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def run_tool(self, *args: str, env=None) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              cwd=self.dir, capture_output=True, text=True,
                              env=env)

    def write_list(self, *lines: str) -> str:
        (self.dir / "list.txt").write_text("".join(f"{l}\n" for l in lines))
        return "list.txt"

    def tree(self) -> dict[str, bytes]:
        problems = self.dir / "problems"
        return {str(p.relative_to(problems)): p.read_bytes()
                for p in sorted(problems.rglob("*")) if p.is_file()}

    def assert_kept(self, kept: set[str]) -> None:
        self.assertEqual(self.tree(), {p: source(p, kept) for p in SOURCES})

    def test_keeps_the_listed_hooks_and_deletes_the_rest(self):
        listed = self.write_list("# ./prepare-corpus.sh example", "# names: two",
                                 "", "a2", "c1")
        result = self.run_tool(listed)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "kept 2 of 6 hooks, deleted 4\n")
        self.assert_kept({"a2", "c1"})

    def test_a_second_run_changes_nothing(self):
        listed = self.write_list("a1", "b1")
        self.assertEqual(self.run_tool(listed).returncode, 0)
        result = self.run_tool(listed)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "kept 2 of 2 hooks, deleted 0\n")
        self.assert_kept({"a1", "b1"})

    def test_the_goal_of_a_name_is_its_first_hook(self):
        result = self.run_tool(self.write_list("b1"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_kept({"b1"})

    def assert_fails(self, args: tuple[str, ...], message: str) -> None:
        """The tool, run with ARGS, fails with MESSAGE on one line of stderr
        and changes nothing."""
        before = self.tree() if (self.dir / "problems").is_dir() else None
        result = self.run_tool(*args)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)
        self.assertTrue(result.stderr.startswith("keep-hooks.py: "), result.stderr)
        self.assertIn(message, result.stderr)
        if before is not None:
            self.assertEqual(self.tree(), before)

    def test_blanks_around_names_and_comments_are_ignored(self):
        listed = self.write_list("  # a comment", "\t", "  a2  ", "\tc1")
        result = self.run_tool(listed)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_kept({"a2", "c1"})

    def test_a_name_with_a_blank_fails(self):
        self.assert_fails((self.write_list("a1", "a2 c1"),),
                          "list.txt:2: a name with a blank in it: a2 c1")

    def test_a_list_without_names_fails(self):
        self.assert_fails((self.write_list("# ./prepare-corpus.sh example", ""),),
                          "list.txt names no goal")

    def test_a_missing_list_fails(self):
        self.assert_fails(("missing.txt",), "cannot read missing.txt")

    def test_a_name_without_a_hook_fails(self):
        self.assert_fails((self.write_list("a1", "zz", "d1"),),
                          "no hook for 2 listed name(s): d1 zz")

    def test_a_name_listed_twice_fails(self):
        self.assert_fails((self.write_list("a1", "c1", "a1"),),
                          "more than once: a1")

    def test_a_corpus_without_hooks_fails(self):
        listed = self.write_list("a1")
        draw = ("--sample", "1", "--cap", "1", "--seed", "1")
        shutil.rmtree(self.dir / "problems")
        for args in ((listed,), draw):
            self.assert_fails(args, "no problems/ directory")
        (self.dir / "problems").mkdir()
        (self.dir / "problems" / "d.v").write_text(SOURCES["d.v"])
        for args in ((listed,), draw):
            self.assert_fails(args, "no hook in problems/**/*.v")

    def assert_odd_hook_fails(self, text: str, line: int) -> None:
        (self.dir / "problems" / "d.v").write_text(text)
        for args in ((self.write_list("a1"),),
                     ("--sample", "1", "--cap", "1", "--seed", "1")):
            self.assert_fails(args, f"problems/d.v:{line}: a hammer_hook in a "
                                    "comment or not of the form")

    def test_a_hook_of_another_form_fails(self):
        self.assert_odd_hook_fails(
            "Lemma d1 : True.\nProof.\nhammer_hook \"M\" \"d1\".\nQed.\n", 3)

    def test_a_hook_split_over_two_lines_fails(self):
        self.assert_odd_hook_fails(
            "Lemma d1 : True.\nProof. hammer_hook\n\"M\" \"d1\".\nQed.\n", 2)

    def test_a_hook_with_a_tab_fails(self):
        self.assert_odd_hook_fails(
            "Lemma d1 : True.\nProof. hammer_hook\t\"M\" \"d1\". exact I. Qed.\n", 2)

    def test_a_hook_in_a_comment_fails(self):
        self.assert_odd_hook_fails(
            "Lemma d1 : True.\nProof. (* (* *)\n hammer_hook \"M\" \"d1\". *) exact I. Qed.\n", 3)

    def test_comments_strings_and_longer_words_are_not_hooks(self):
        (self.dir / "problems" / "d.v").write_text(
            "Definition my_hammer_hook := \"(* hammer_hook_x\".\n"
            "(* a (* nested *) comment, \"a string (* in it\" *)\n"
            "Lemma d1 : True.\nProof. hammer_hook \"M\" \"d1\". exact I. Qed.\n")
        result = self.run_tool(self.write_list("d1"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "kept 1 of 7 hooks, deleted 6\n")

    def draw(self, *args: str, env=None) -> list[str]:
        result = self.run_tool(*args, env=env)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.splitlines()

    def test_the_draw_is_fixed_by_its_seed(self):
        before = self.tree()
        drawn = self.draw("--sample", "3", "--cap", "2", "--seed", "20261123")
        self.assertEqual(self.tree(), before)
        # The value pins the order of the hooks and the use of
        # random.Random(seed).shuffle that every frozen list was drawn with.
        self.assertEqual(drawn, ["a1", "a3", "c1"])
        for seed in ("0", "123"):
            env = dict(os.environ, PYTHONHASHSEED=seed, LC_ALL="C")
            self.assertEqual(self.draw("--sample", "3", "--cap", "2", "--seed",
                                       "20261123", env=env), drawn)

    def test_the_draw_respects_the_cap_and_counts_a_name_once(self):
        for seed in range(20):
            drawn = self.draw("--sample", "3", "--cap", "1", "--seed", str(seed))
            # One per file: a.v, b.v (b1 either way) and c.v; d.v has none.
            self.assertEqual(len(drawn), 3)
            self.assertIn("b1", drawn)
            self.assertIn("c1", drawn)
        everything = self.draw("--sample", "5", "--cap", "9", "--seed", "1")
        self.assertEqual(everything, ["a1", "a2", "a3", "b1", "c1"])

    def test_a_draw_short_of_its_size_fails(self):
        self.assert_fails(("--sample", "4", "--cap", "1", "--seed", "1"),
                          "4 goals asked, but only 3 can be drawn under a cap "
                          "of 1 per file")

    def test_a_name_drawn_again_takes_no_place_under_the_cap(self):
        for path in SOURCES:
            (self.dir / "problems" / path).unlink()
        (self.dir / "problems" / "e.v").write_text(
            "".join(f"Proof.{hook(name)} exact I. Qed.\n" for name in ("x", "x", "y")))
        for seed in range(20):
            self.assertEqual(self.draw("--sample", "2", "--cap", "2", "--seed",
                                       str(seed)), ["x", "y"])

    def test_list_and_draw_exclude_each_other(self):
        self.assertEqual(self.run_tool("list.txt", "--sample", "1", "--cap", "1",
                                       "--seed", "1").returncode, 2)
        self.assertEqual(self.run_tool("--sample", "1", "--seed", "1").returncode, 2)

    def test_a_size_or_cap_below_one_is_a_usage_error(self):
        for sample, cap in (("0", "1"), ("1", "0"), ("-1", "1")):
            result = self.run_tool("--sample", sample, "--cap", cap, "--seed", "1")
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("not a positive number", result.stderr)


if __name__ == "__main__":
    unittest.main()
