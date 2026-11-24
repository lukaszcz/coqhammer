#!/usr/bin/env python3
"""Verdicts of classify-contradictory.py on hand-made problems, sidecars and
prover outputs, and on two real captured ContradictoryAxioms cores."""

from __future__ import annotations

import hashlib
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "eval" / "tools" / "classify-contradictory.py"
CORES = ROOT / "tests" / "plugin" / "cores"

# The formulas of problem A, in the order of the file, with their origins: a
# local typing, a local definition, a local auxiliary axiom (a case axiom
# minted while translating the hypothesis h), an axiom shared by a global and
# a hypothesis, a global inverse, a global lemma only A has, an auxiliary
# axiom of the goal (a lambda lifted from it), the typing of a local function
# f, the axioms of the background (one fixed, and two the TPTP writer adds:
# the arity variants of the global S and of the local f) and the conjecture.
COMMON = [
    ("$_arrow_5", "axiom", "![X1]:(t(X1,c_arrow(cnat,cnat)) => p(X1))",
     "global:Corelib.Init.Datatypes.S,hyp:g"),
    ("$_case_bool$7", "axiom", "![X1]:(X1 = ctrue | X1 = cfalse)", "hyp:h"),
    ("$_def_d", "axiom", "cd = cS(cn)", "hyp:d"),
    ("$_discrim_O$S", "axiom", "![X1]:(~(cO = cS(X1)))", "global:Corelib.Init.Datatypes.nat"),
    ("$_inversion_fin", "axiom", "![X1,X2]:(cfin(X1,X2) => ?[X3]:(X1 = cS(X3)))",
     "global:spec_defs.fin"),
    ("$_typeof_x", "axiom", "cfin(cO,cx)", "hyp:x"),
    ("$_lam_3", "axiom", "![X1]:(happ(c_lam_3,X1) = cS(X1))", "goal"),
    ("$_typeof_f", "axiom", "![X1]:(t(X1,cnat) => t(cf_a1(X1),cnat))", "hyp:f"),
    ("$adef_S_$a1", "axiom", "![X1]:(happ(cS,X1) = cS(X1))", "background"),
    ("$adef_f_$a1", "axiom", "![X1]:(happ(cf,X1) = cf_a1(X1))", "background"),
    ("_HAMMER_COQ_TRUE", "axiom", "$true", "background"),
]
GOAL = ("_HAMMER_GOAL", "conjecture", "$false | cx = cx", "goal")


def lemma(name: str) -> tuple[str, str, str, str]:
    return (name, "axiom", "![X1]:(cS(X1) = cO => $false)", f"global:{name}")


PROBLEM_A = COMMON[:6] + [lemma("lemma_a")] + COMMON[6:] + [GOAL]
PROBLEM_B = COMMON[:6] + [lemma("lemma_b")] + COMMON[6:] + [GOAL]


def formula_line(name: str, role: str, formula: str) -> str:
    return f"fof('{name}', {role}, {formula})."


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_problem(directory: Path, formulas) -> tuple[Path, Path]:
    """The problem and its sidecar, in DIRECTORY under the hook's names."""
    directory.mkdir(parents=True)
    problem = directory / "goal.p"
    problem.write_text("".join(formula_line(*f[:3]) + "\n" for f in formulas))
    sidecar = directory / "goal.prov"
    lines = sorted(f"{name}\t{origins}\n" for name, _, _, origins in formulas)
    sidecar.write_text(f"# sha256 {sha256(problem)}\n" + "".join(lines))
    return problem, sidecar


def quoted(name: str) -> str:
    return f"'{name}'"


# The outputs, in the forms eval/atp/Makefile stores (see tests/plugin/cores).
def eprover_output(names, status="ContradictoryAxioms", end=True) -> str:
    lines = [f"% SZS status {status}", "% SZS output start CNFRefutation"]
    lines += [f"fof({quoted(n)}, axiom, $true, file('goal.p', {quoted(n)}))." for n in names]
    if end:
        lines.append("% SZS output end CNFRefutation")
    return "\n".join(lines) + "\n"


def global_slice(problem, cited) -> str:
    """The global slice of PROBLEM for a core citing CITED."""
    lines = [formula_line(*f[:3]) for f in problem if f[0] in cited]
    lines.append("fof('_HAMMER_GOAL', conjecture, $false).")
    return "".join(line + "\n" for line in lines)


def vampire_output(names, status="ContradictoryAxioms") -> str:
    # Vampire quotes a name only when TPTP requires it.
    def atom(name):
        return name if name[0].islower() and name.replace("_", "a").isalnum() else quoted(name)
    lines = [f"% SZS status {status} for goal", "% SZS output start Proof for goal"]
    lines += [f"  file('goal.p',{atom(n)}))." for n in names]
    lines.append("% SZS output end Proof for goal")
    return "\n".join(lines) + "\n"


def cvc4_output(names) -> str:
    lines = ["% SZS status ContradictoryAxioms for goal", "% SZS output start UnsatCore "]
    lines += [quoted(n) for n in names]
    lines.append("% SZS output end UnsatCore ")
    return "\n".join(lines) + "\n"


def z3_output(names) -> str:
    return ("% SZS status ContradictoryAxioms\n% SZS core "
            + " ".join(f"|{quoted(n)}|" for n in names) + "\n")


class ClassifyContradictoryTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.slices = self.tmp / "slices"
        self.slices.mkdir()
        # Two inputs that share their leaf names, as one goal's problems of
        # two cells do.
        self.problem_a, self.sidecar_a = write_problem(self.tmp / "problems" / "knn-32", PROBLEM_A)
        self.problem_b, self.sidecar_b = write_problem(self.tmp / "problems" / "knn-128", PROBLEM_B)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def output(self, cell: str, text: str) -> Path:
        path = self.tmp / "o" / cell / "goal.p"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def run_classifier(self, problem, sidecar, output, prover="eprover", *options,
                       slice_dir=None) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--prover", prover,
             "--slice-dir", str(slice_dir or self.slices),
             *options, str(problem), str(sidecar), str(output)],
            capture_output=True, text=True, check=False)

    def classify(self, problem, sidecar, output, prover="eprover", *options) -> tuple[str, str]:
        result = self.run_classifier(problem, sidecar, output, prover, *options)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout, result.stderr

    def assert_verdict(self, expected, problem, sidecar, output, prover="eprover",
                       *options, reason=None) -> None:
        stdout, stderr = self.classify(problem, sidecar, output, prover, *options)
        self.assertEqual(stdout, expected + "\n", stderr)
        if reason is not None:
            self.assertIn(reason, stderr)

    def slice_files(self) -> list[str]:
        return sorted(path.name for path in self.slices.iterdir())

    def test_local_typing(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["$_inversion_fin", "$_typeof_x"]))
        self.assert_verdict("context-dependent", self.problem_a, self.sidecar_a, output)
        self.assertEqual(self.slice_files(), [])

    def test_local_definition(self) -> None:
        output = self.output("vampire-knn-32", vampire_output(["$_def_d", "$_discrim_O$S"]))
        self.assert_verdict("context-dependent", self.problem_a, self.sidecar_a, output, "vampire")

    def test_local_auxiliary_axiom(self) -> None:
        output = self.output("cvc4-knn-32", cvc4_output(["$_case_bool$7", "lemma_a"]))
        self.assert_verdict("context-dependent", self.problem_a, self.sidecar_a, output, "cvc4")

    def test_goal_auxiliary_axiom(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["$_lam_3", "lemma_a"]))
        self.assert_verdict("context-dependent", self.problem_a, self.sidecar_a, output)
        self.assertEqual(self.slice_files(), [])

    def test_arity_variant_of_a_local_function(self) -> None:
        # The definition of an arity variant of the hypothesis f is
        # background: it extends the global axioms conservatively, so a core
        # of it and globals is global-only and its slice holds it.
        cited = ["lemma_a", "$adef_f_$a1", "$_discrim_O$S"]
        output = self.output("vampire-knn-32", vampire_output(cited))
        self.assert_verdict("global-only", self.problem_a, self.sidecar_a, output, "vampire")
        self.assertEqual((self.slices / "goal.global-slice.p").read_text(),
                         global_slice(PROBLEM_A, cited))

    def test_axiom_shared_with_a_hypothesis(self) -> None:
        output = self.output("z3-knn-32", z3_output(["$_arrow_5", "lemma_a"]))
        self.assert_verdict("context-dependent", self.problem_a, self.sidecar_a, output, "z3")

    def test_global_only_and_its_slice(self) -> None:
        cited = ["lemma_a", "_HAMMER_COQ_TRUE", "$_discrim_O$S", "$adef_S_$a1"]
        for prover, text in (("eprover", eprover_output(cited)),
                             ("vampire", vampire_output(cited)),
                             ("cvc4", cvc4_output(cited)),
                             ("z3", z3_output(cited))):
            with self.subTest(prover=prover):
                output = self.output(f"{prover}-knn-32", text)
                self.assert_verdict("global-only", self.problem_a, self.sidecar_a, output, prover)
                self.assertEqual(self.slice_files(), ["goal.global-slice.p"])
                self.assertEqual((self.slices / "goal.global-slice.p").read_text(),
                                 global_slice(PROBLEM_A, cited))
                (self.slices / "goal.global-slice.p").unlink()

    def test_unknown_provenance(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["$_inversion_fin", "$_typeof_y"]))
        self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output,
                            reason="cites $_typeof_y, which the sidecar does not list")

    def test_empty_core(self) -> None:
        output = self.output("eprover-knn-32", eprover_output([]))
        self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output, reason="empty core")
        output = self.output("z3-knn-32", z3_output([]))
        self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output, "z3",
                            reason="empty core")

    def test_incomplete_and_unreadable_cores(self) -> None:
        cited = ["lemma_a", "$_discrim_O$S"]
        cases = [
            ("eprover", eprover_output(cited, end=False), "incomplete core"),
            ("eprover", eprover_output(cited) + "fof('lemma_a', axiom, $true, file('goal.p', 'lemma_a')).\n",
             "a record outside its output"),
            ("eprover", eprover_output(cited).replace("file('goal.p', 'lemma_a')).", "file('goal.p', "),
             "no file(SOURCE, NAME) record"),
            ("vampire", "\n".join(vampire_output(cited).splitlines()[:-1]) + "\n", "incomplete core"),
            ("eprover", eprover_output(cited).replace("end CNFRefutation", "end Proof"),
             "incomplete core"),
            ("cvc4", cvc4_output(cited).replace("'lemma_a'", "'lemma_a"), "not a name"),
            ("z3", z3_output(cited).replace("|'lemma_a'|", "|'lemma_a'"), "unreadable core"),
            ("z3", z3_output(cited) + "unsat\n", "incomplete core"),
        ]
        for prover, text, reason in cases:
            with self.subTest(prover=prover, reason=reason):
                output = self.output(f"{prover}-knn-32", text)
                self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output, prover,
                                    reason=reason)
        self.assertEqual(self.slice_files(), [])

    def test_status_other_than_contradictory_axioms(self) -> None:
        cited = ["lemma_a", "$_discrim_O$S"]
        for status in ("Theorem", "GaveUp", "Timeout"):
            with self.subTest(status=status):
                output = self.output("eprover-knn-32", eprover_output(cited, status=status))
                self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output,
                                    reason=f"is {status}")
        output = self.output("eprover-knn-32", eprover_output(cited).replace("% SZS status", "% SZS"))
        self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output,
                            reason="0 status lines")
        for second in ("ContradictoryAxioms", "Theorem"):
            with self.subTest(second=second):
                output = self.output("eprover-knn-32", f"% SZS status {second}\n"
                                     + eprover_output(cited))
                self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output,
                                    reason="2 status lines")

    def test_sidecar_problems(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["lemma_a"]))
        self.assert_verdict("unknown", self.problem_a, self.tmp / "missing.prov", output,
                            reason="no sidecar")
        lines = self.sidecar_a.read_text().splitlines(keepends=True)
        broken = self.tmp / "broken.prov"
        cases = [
            ("".join(lines[1:]), "does not begin with its problem's hash"),
            ("".join(lines[:-1]), "does not list the formulas of the problem"),
            ("".join(lines) + "lemma_c\tglobal:lemma_c\n", "does not list the formulas of the problem"),
            ("".join(lines).replace("\tbackground", "\tbuiltin"), "malformed line"),
            ("".join(lines).replace("\thyp:x", "\t"), "malformed line"),
        ]
        for text, reason in cases:
            with self.subTest(reason=reason):
                broken.write_text(text)
                self.assert_verdict("unknown", self.problem_a, broken, output, reason=reason)

    def test_swapped_sidecars(self) -> None:
        # The two sidecars name the same formulas but for lemma_a and lemma_b,
        # and the core cites only names both list: only the hash tells them
        # apart.
        output = self.output("eprover-knn-32", eprover_output(["$_discrim_O$S", "_HAMMER_COQ_TRUE"]))
        self.assert_verdict("global-only", self.problem_a, self.sidecar_a, output)
        (self.slices / "goal.global-slice.p").unlink()
        b_listed = self.tmp / "b-listed.prov"
        b_listed.write_text(self.sidecar_b.read_text().replace("lemma_b", "lemma_a"))
        for sidecar in (self.sidecar_b, b_listed):
            with self.subTest(sidecar=sidecar.name):
                self.assert_verdict("unknown", self.problem_a, sidecar, output,
                                    reason="is not that of the problem")
                self.assert_verdict("unknown", self.problem_b, self.sidecar_a, output,
                                    reason="is not that of the problem")
        self.assertEqual(self.slice_files(), [])

    def test_swapped_outputs(self) -> None:
        output_a = self.output("eprover-knn-32", eprover_output(["lemma_a", "$_discrim_O$S"]))
        output_b = self.output("eprover-knn-128", eprover_output(["lemma_b", "$_discrim_O$S"]))
        for problem, sidecar, own, other in ((self.problem_a, self.sidecar_a, output_a, output_b),
                                             (self.problem_b, self.sidecar_b, output_b, output_a)):
            with self.subTest(problem=problem.parent.name):
                self.assert_verdict("global-only", problem, sidecar, own,
                                    "eprover", "--expect-output-sha256", sha256(own))
                self.assert_verdict("unknown", problem, sidecar, other,
                                    "eprover", "--expect-output-sha256", sha256(own),
                                    reason="does not have the expected SHA-256")
                self.assert_verdict("unknown", problem, sidecar, other,
                                    reason="which the sidecar does not list")

    def test_full_global_slice(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["lemma_a"], end=False))
        self.assert_verdict("unknown", self.problem_a, self.sidecar_a, output,
                            "eprover", "--full-global-slice", reason="incomplete core")
        self.assertEqual(self.slice_files(), ["goal.full-global-slice.p"])
        expected = [formula_line(*f[:3]) for f in PROBLEM_A
                    if all(o == "background" or o.startswith("global:") for o in f[3].split(","))]
        expected.append("fof('_HAMMER_GOAL', conjecture, $false).")
        self.assertEqual((self.slices / "goal.full-global-slice.p").read_text(),
                         "".join(line + "\n" for line in expected))
        self.assertEqual(len(expected), 7)
        (self.slices / "goal.full-global-slice.p").unlink()
        # A mismatched sidecar gives no slice.
        self.assert_verdict("unknown", self.problem_a, self.sidecar_b, output,
                            "eprover", "--full-global-slice")
        self.assertEqual(self.slice_files(), [])

    def test_log(self) -> None:
        log = self.tmp / "verdicts.tsv"
        local = self.output("eprover-knn-32", eprover_output(["$_typeof_x"]))
        self.classify(self.problem_a, self.sidecar_a, local, "eprover", "--log", str(log),
                      "--problem-id", "knn-32/goal")
        self.classify(self.problem_b, self.sidecar_a, local, "vampire", "--log", str(log))
        self.classify(self.tmp / "missing.p", self.sidecar_a, local, "z3", "--log", str(log),
                      "--problem-id", "missing")
        self.assertEqual(log.read_text(), "".join([
            "problem_id\tinput_sha256\tprover\tverdict\n",
            f"knn-32/goal\t{sha256(self.problem_a)}\teprover\tcontext-dependent\n",
            f"{self.problem_b}\t{sha256(self.problem_b)}\tvampire\tunknown\n",
            "missing\t-\tz3\tunknown\n",
        ]))

    def test_unwritable_slice(self) -> None:
        # The verdict is printed and logged before the slice is written.
        output = self.output("eprover-knn-32", eprover_output(["lemma_a", "$_discrim_O$S"]))
        not_a_directory = self.tmp / "file"
        not_a_directory.write_text("")
        for slice_dir in (self.tmp / "missing" / "slices", not_a_directory):
            with self.subTest(slice_dir=slice_dir.name):
                log = self.tmp / f"{slice_dir.name}.tsv"
                result = self.run_classifier(self.problem_a, self.sidecar_a, output, "eprover",
                                             "--log", str(log), slice_dir=slice_dir)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(result.stdout, "global-only\n")
                self.assertEqual(result.stderr.splitlines(), [
                    f"classify-contradictory: cannot write the slice "
                    f"{slice_dir / 'goal.global-slice.p'}: "
                    + ("No such file or directory" if slice_dir != not_a_directory
                       else "Not a directory")])
                self.assertEqual(log.read_text().splitlines()[1:], [
                    f"{self.problem_a}\t{sha256(self.problem_a)}\teprover\tglobal-only"])

    def test_unwritable_log(self) -> None:
        output = self.output("eprover-knn-32", eprover_output(["lemma_a", "$_discrim_O$S"]))
        log = self.tmp / "missing" / "verdicts.tsv"
        result = self.run_classifier(self.problem_a, self.sidecar_a, output, "eprover",
                                     "--log", str(log))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout, "global-only\n")
        self.assertEqual(result.stderr.splitlines(), [
            f"classify-contradictory: cannot write to the log {log}: No such file or directory"])
        self.assertEqual(self.slice_files(), ["goal.global-slice.p"])

    def test_real_captures(self) -> None:
        # The ContradictoryAxioms cores E and Vampire found for x : fin 0 (see
        # tests/plugin/cores/README.md), on a problem with the formulas they
        # cite.
        captures = {
            "eprover": ("g05-eprover.contradictory.out", [
                "$_inversion_spec_defs.fin",
                "$_discrim_Corelib.Init.Datatypes.O$Corelib.Init.Datatypes.S",
                "$adef_Corelib.Init.Datatypes.S_$a1",
                "$_typeof_x",
                "$_typeof_Corelib.Init.Datatypes.O",
            ]),
            "vampire": ("g05-vampire.contradictory.out", [
                "$_def_Corelib.BinNums.IntDef.Z.of_N$Npos",
                "$_def_Corelib.BinNums.IntDef.Z.of_nat$S",
                "$_def_Corelib.Init.Nat.succ",
                "$_def_Corelib.Init.Nat.zero",
                "$_def_Stdlib.micromega.ZifyInst.Op_O",
                "$_discrim_Corelib.Numbers.BinNums.Z0$Corelib.Numbers.BinNums.Zpos",
                "$_inversion_spec_defs.fin",
                "$_typeof_Corelib.Init.Nat.zero",
                "$_typeof_x",
                "Stdlib.ZArith.Znat.Nat2Z.inj_0",
                "$adef_Corelib.BinNums.PosDef.Pos.of_succ_nat_$a1",
                "$adef_Corelib.BinNums.IntDef.Z.of_nat_$a1",
                "$adef_Corelib.Init.Datatypes.S_$a1",
                "$adef_Corelib.Numbers.BinNums.Zpos_$a1",
                "$adef_Corelib.Numbers.BinNums.Npos_$a1",
                "$adef_Corelib.BinNums.IntDef.Z.of_N_$a1",
            ]),
        }
        for prover, (capture, cited) in captures.items():
            for local in (True, False):
                with self.subTest(prover=prover, local=local):
                    formulas = [(name, "axiom", "$true",
                                 "hyp:x" if local and name == "$_typeof_x" else "global:g")
                                for name in cited]
                    formulas.append(("unrelated", "axiom", "$true", "global:unrelated"))
                    formulas.append(GOAL)
                    problem, sidecar = write_problem(self.tmp / prover / str(local), formulas)
                    self.assert_verdict("context-dependent" if local else "global-only",
                                        problem, sidecar, CORES / capture, prover)
                    if not local:
                        self.assertEqual((self.slices / "goal.global-slice.p").read_text(),
                                         global_slice(formulas, cited))


if __name__ == "__main__":
    unittest.main()
