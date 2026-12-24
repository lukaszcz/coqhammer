#!/usr/bin/env python3
"""The refutations check-consistency.py reports and the lemmas it curates, with
stand-ins for the provers."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-consistency.py"
# Refutes the axiom bad, and says nothing about the axiom silent; takes the
# axioms in the role ROLE only, and the conjecture $false only.
PROVER = """#!/bin/sh
for file; do :; done
grep -q "^fof('.*', conjecture, \\$false)\\.$" "$file" || exit 1
grep -q "^fof('ax,1', ROLE, silent)" "$file" && exit 1
if grep -q "^fof('ax,1', ROLE, bad)" "$file"; then echo "% SZS status ContradictoryAxioms"
elif grep -q "^fof('ax,1', ROLE, " "$file"; then echo "% SZS status CounterSatisfiable"; fi
"""


class CheckConsistencyTest(unittest.TestCase):
    def test_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for name, role in ("eprover", "hypothesis"), ("vampire", "axiom"):
                (tmp / name).write_text(PROVER.replace("ROLE", role))
                (tmp / name).chmod(0o755)
            (tmp / "htimeout").write_text('#!/bin/sh\nshift\nexec "$@"\n')
            (tmp / "htimeout").chmod(0o755)
            for name, axiom in ("M.good'", "good"), ("M.vacuous", "bad"), ("M.silent", "silent"):
                (tmp / f"{name}.p").write_text(
                    f"fof('ax,1', axiom, {axiom}).\nfof('lemma', conjecture, (p => q(X))).\n")

            def check(*args):
                result = subprocess.run([SCRIPT, tmp, *args], capture_output=True, text=True,
                                        env=dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}"))
                return result.returncode, result.stdout

            lemmas = tmp / "lemmas.txt"
            lemmas.write_text("# comment\n\nM.good'\nM.absent\n")
            self.assertEqual(check(lemmas), (0, "1 lemmas: 0 refutations, 0 runs without a status\n"))
            lemmas.write_text("M.good'\nM.vacuous\nM.silent\n")
            self.assertEqual(check(lemmas), (1, """\
REFUTED M.vacuous by eprover
REFUTED M.vacuous by vampire
NO STATUS M.silent from eprover
NO STATUS M.silent from vampire
3 lemmas: 2 refutations, 2 runs without a status
"""))
            self.assertEqual(check("--curate"), (0, "M.good'\n"))


if __name__ == "__main__":
    unittest.main()
