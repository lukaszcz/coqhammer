"""Regenerate the selected Hammer input and check each one-change control."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


sources = Path(__file__).resolve().parent
carrier = "cEtaSem_2ePoint_2et___24t"


def compile_fixture(work, filename):
    shutil.copy(sources / filename, work)
    run = subprocess.run(
        ["rocq", "c", filename], cwd=work, env=dict(os.environ, TMPDIR=str(work)),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60,
    )
    if run.returncode or "Closed under the global context" not in run.stdout:
        raise RuntimeError(run.stdout)
    return run.stdout


def check_status(path, rows, command, expected):
    path.write_text("\n".join(rows) + "\n")
    run = subprocess.run(command + [str(path)], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=20)
    if not re.search(r"SZS status " + expected + r"\b", run.stdout):
        raise RuntimeError(f"{path.name} expected {expected}\n{run.stdout}")
    print(f"{path.stem}: {expected}")


def check(work):
    compile_fixture(work, "EtaSem.v")
    log = compile_fixture(work, "EtaChoice.v")
    dump, = re.findall(r"Writing translated problem to file '([^']+\.p)'", log)
    rows = Path(dump).read_text().splitlines()
    inverse, = (row for row in rows if row.startswith("fof('$_inversion_EtaSem.marked',"))
    var, = re.findall(r"!\[(\w+)\]", inverse)
    guard = f"({carrier}({var}) => "
    assert inverse.count(guard) == 1 and inverse.endswith("))."), inverse
    unguarded_inverse = inverse.replace(guard, "", 1)[:-3] + ")."
    omitted = [unguarded_inverse if row == inverse else row for row in rows]
    goal, = (row for row in rows if ", conjecture," in row)

    vampire = ["vampire", "--saturation_algorithm", "fmb", "-t", "5"]
    eprover = ["eprover", "--auto", "--cpu-limit=5"]
    check_status(work / "guarded.p", rows, vampire, "CounterSatisfiable")
    check_status(work / "omit.p", omitted, eprover, "Theorem")
    check_status(work / "omit-axioms.p", [r for r in omitted if r != goal],
                 eprover, "Unsatisfiable")

    # The last lambda binder is x : Point.t in both lifted functions. The
    # specialized lambda also has a term-level equation. Guard all three.
    guarded_lambdas = []
    count = 0
    for row in omitted:
        if row.startswith("fof('$_lam_"):
            binders, = re.findall(r"!\[([\w,]+)\]", row)
            x = binders.split(",")[-1]
            assert row.count("]:(") == 1 and row.endswith("))."), row
            row = row.replace("]:(", f"]:({carrier}({x}) => (")[:-1] + ")."
            count += 1
        guarded_lambdas.append(row)
    assert count == 3, count
    check_status(work / "omit-guard-lambdas.p", guarded_lambdas, vampire, "CounterSatisfiable")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        check(Path(scratch))
