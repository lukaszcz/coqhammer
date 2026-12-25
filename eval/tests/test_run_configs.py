#!/usr/bin/env python3
"""The goals run-configs.py draws from a corpus, the output directories it
refuses, the CPU time of a prover run that is killed, the continuation of an
interrupted run, and the summary it computes from a runs.tsv; none needs a
prover or Rocq."""

import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

DRIVER = Path(__file__).resolve().parents[1] / "run-configs.py"
spec = importlib.util.spec_from_file_location("run_configs", DRIVER)
run_configs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run_configs)


def driver(*args):
    return subprocess.run([DRIVER, *map(str, args)], capture_output=True, text=True)


def script(path, text):
    path.write_text("#!/bin/sh\n" + text)
    path.chmod(0o755)


def proof(name):
    return f'Lemma {name} : True.\nProof.\n  hammer_hook "c" "{name}".\n  exact I.\nQed.\n'


class RunConfigsTest(unittest.TestCase):
    def test_goals(self):
        with tempfile.TemporaryDirectory() as tmp:
            corpus = Path(tmp)
            (corpus / "problems" / "sub").mkdir(parents=True)
            (corpus / "problems" / "a.v").write_text("".join(map(proof, ["g1", "g2", "g3", "g4"])))
            # A later hook of a name is not a goal of its own.
            (corpus / "problems" / "sub" / "b.v").write_text("".join(map(proof, ["g5", "g6", "g1"])))
            result = driver("--corpus", corpus, "--goals")
            self.assertEqual(result.stdout.split(), ["g1", "g2", "g3", "g4", "g5", "g6"])
            draw = driver("--corpus", corpus, "--goals", "--sample", 4, "--cap", 2, "--seed", 7)
            self.assertEqual(draw.stdout.split(), ["g1", "g4", "g5", "g6"])
            again = driver("--corpus", corpus, "--goals", "--sample", 4, "--cap", 2, "--seed", 7)
            self.assertEqual(again.stdout, draw.stdout)
            short = driver("--corpus", corpus, "--goals", "--sample", 5, "--cap", 2, "--seed", 7)
            self.assertNotEqual(short.returncode, 0)
            self.assertIn("only 4 can be drawn", short.stderr)
            # Names whose first hooks are all in a.v count for that file only.
            (corpus / "problems" / "a.v").write_text("".join(map(proof, ["g1", "g2", "g3"])))
            (corpus / "problems" / "sub" / "b.v").write_text("".join(map(proof, ["g1", "g2", "g3"])))
            twice = driver("--corpus", corpus, "--goals", "--sample", 2, "--cap", 1, "--seed", 7)
            self.assertIn("only 1 can be drawn", twice.stderr)

    def test_open_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            corpus = Path(tmp).resolve() / "corpus"
            (corpus / "problems").mkdir(parents=True)
            # The corpus, its parent, a directory of something else, and one
            # with the names of the output of a run but no run.txt.
            for out, inputs in ((corpus, [corpus]), (corpus.parent, [corpus]),
                                (corpus, []), (corpus.parent, [])):
                with self.assertRaises(SystemExit):
                    run_configs.open_output(out, inputs, "a run")
            self.assertTrue((corpus / "problems").is_dir())
            out = corpus.parent / "out"
            for description, kept in ("a run", []), ("a run", ["a.v"]), ("another run", []):
                run_configs.open_output(out, [corpus], description)
                self.assertEqual(os.listdir(out / "corpus"), kept)
                (out / "corpus" / "a.v").touch()
                (out / "runs.tsv").touch()

    def test_continue(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / "corpus" / "problems").mkdir(parents=True)
            (tmp / "corpus" / "problems" / "a.v").write_text(proof("g1") + proof("g2"))
            (tmp / "configs").write_text("plain\n")
            (tmp / "bin").mkdir()
            # The hook of Rocq: the replay fails until the file fixed is there.
            script(tmp / "bin" / "rocq", f"""\
{{ read mode; read cells; }} < coqhammer.opt
[ "$cells" = knn-32 ] || exit 1
echo $mode >> {tmp}/calls
if [ $mode = gen-atp ]; then
  mkdir -p atp/problems/knn-32
  for g in g1 g2; do echo "fof(c, conjecture, $g)." > atp/problems/knn-32/$g.p; done
else
  [ -e {tmp}/fixed ] || exit 1
  mkdir -p out/eprover-knn-32
  echo "Success g1" > out/eprover-knn-32/g1.out
fi
""")
            script(tmp / "bin" / "eprover", f"""\
for file; do :; done
echo $(basename $file) >> {tmp}/calls
echo "# SZS status Theorem"
""")

            def run(*options):
                (tmp / "calls").write_text("")
                result = subprocess.run(
                    [DRIVER, "--corpus", tmp / "corpus", "--configs", tmp / "configs", "--out", tmp / "out",
                     "--cells", "knn-32", "--provers", "eprover", "--rounds", "1", *options],
                    capture_output=True, text=True,
                    env=dict(os.environ, PATH=f"{tmp / 'bin'}:{os.environ['PATH']}"))
                return result, sorted((tmp / "calls").read_text().split())

            result, calls = run()
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(calls, ["g1.p", "g2.p", "gen-atp", "reconstr"])
            # A prover run that was cut short, with a part of its output.
            (tmp / "out/rounds/r1/plain/knn-32/t/eprover/g2.time").write_text("")
            (tmp / "out/rounds/r1/plain/knn-32/o/eprover/g2.p").write_text("")
            (tmp / "fixed").touch()
            result, calls = run("--jobs", "1")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(calls, ["g2.p", "reconstr"])
            self.assertIn("plain\t1\n", result.stdout)
            self.assertEqual((tmp / "out/runs.tsv").read_text().count("Theorem"), 2)
            # The run is complete, and another one with other options is not.
            self.assertEqual(run()[1], [])
            self.assertEqual(run("--atp-time", "3")[1], ["g1.p", "g2.p", "gen-atp", "reconstr"])
            # A prover that says nothing is broken, unless it ran to its limit.
            script(tmp / "bin" / "eprover", "")
            self.assertIn("eprover gave no SZS status", run("--atp-time", "1")[0].stderr)
            script(tmp / "bin" / "eprover", "sleep 1\n")
            self.assertEqual(run("--atp-time", "1")[0].returncode, 0)

    def test_killed_prover(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "i" / "f").mkdir(parents=True)
            (work / "i" / "f" / "g.smt2").write_text("(check-sat)\n")
            # As htimeout at the limit: it dies without waiting for the prover.
            script(work / "htimeout", "sleep 1\nkill -KILL $$\n")
            with mock.patch.dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}"):
                status, cpu, _ = run_configs.prove(work, "cvc5", "g", 1)
        self.assertEqual(status, "none")
        self.assertGreaterEqual(cpu, 1)

    def test_summary(self):
        rows = ["round\tconfiguration\tgoal\tcell\tprover\tstatus\tcpu_seconds\treconstructed"]

        def add(round, config, goal, cell, status, cpu, done):
            rows.append(f"{round}\t{config}\t{goal}\t{cell}\teprover\t{status}\t{cpu}\t{done}")

        for r in (1, 2):
            # gain: reconstructed under new in both rounds, never under old.
            add(r, "old", "gain", "knn-32", "GaveUp", 1.0, 0)
            add(r, "new", "gain", "knn-32", "Theorem", 2.0, 1)
            # loss: the reverse, in another cell.
            add(r, "old", "loss", "knn-128", "Theorem", 3.0, 1)
            add(r, "new", "loss", "knn-128", "-", "-", 0)
            # flaky: reconstructed under new in round 1 only.
            add(r, "old", "flaky", "knn-32", "Theorem", 4.0, 0)
            add(r, "new", "flaky", "knn-32", "ContradictoryAxioms", 6.0, int(r == 1))
        with tempfile.TemporaryDirectory() as tmp:
            tsv = Path(tmp) / "runs.tsv"
            tsv.write_text("\n".join(rows) + "\n")
            result = driver("--summarize", tsv, "--compare", "old", "new")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, """\
goals reconstructed, of 3
configuration\tround 1\tround 2
old\t1\t1
new\t2\t1

goals reconstructed per cell, of 3
configuration\tcell\tround 1\tround 2
old\tknn-32\t0\t0
old\tknn-128\t1\t1
new\tknn-32\t2\t1
new\tknn-128\t0\t0

new against old
stable gains: 1
  gain
stable losses: 1
  loss
intermittent: 1
prover CPU seconds: old 16.0, new 16.0
median CPU seconds on the 2 outputs proved under both: old 4.00, new 6.00
""")


if __name__ == "__main__":
    unittest.main()
