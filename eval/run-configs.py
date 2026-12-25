#!/usr/bin/env python3
"""Count the goals of a corpus that CoqHammer reconstructs under each of a
set of configurations.

DIR of --corpus is a work directory of prepare-corpus.sh, which holds
problems/, the corpus with its hammer_hook calls.  A goal is the first hook of
a name, in the byte order of the file paths and then in the order of the file;
the run takes every goal, or a sample of them.  Each configuration copies the
files of the goals to OUT/configs/NAME/problems, without the other hooks, adds
its vernacular after the Hammer import of every file and generates the
problems of every goal (the hook's mode gen-atp).  Then, in each round, each
prover runs on the problem of each goal and cell, and every proof found is
replayed in the hook's mode reconstr.  The configurations take turns in going
first.  When configurations have byte-identical problems for a goal and a cell,
the prover runs once in the round and each of them gets the output.

The configurations file has one configuration per line: a name, then
optionally prefix=DIR, the install prefix of another plugin build (such as
rebuild-config.sh writes), then the vernacular added to every file, typically
"Set Hammer X. Unset Hammer Y.", which may be empty: the plugin's defaults.
Without prefix=DIR, the configuration runs the installed plugin, which this
script does not build: run make install at the root of the checkout first.
Empty lines and lines that begin with # are ignored.

--sample N --cap C --seed S draws N goals: the goals, in the order above, are
shuffled by Python's random.Random(S) and walked, skipping a goal whose file
has C goals drawn already.  --intros replaces
each hook call by "assert_succeeds (intros; hammer_hook ...)", so that the
hook sees the goal with its hypotheses introduced, and the proof script after
it the goal as it was.

OUT/runs.tsv gets a row per round, configuration, goal, cell and prover: the
prover's SZS status ("-" for a goal without a problem in the cell), the user
and system CPU seconds of the prover run (the elapsed seconds, when it was
killed at its limit and gave no status) and whether the output was
reconstructed (1 or 0).  The summary, printed and written to OUT/summary.txt,
counts per configuration and round the goals reconstructed from any output of
any cell, of all goals of the run, then the same per cell.  It compares two
configurations A and B (--compare, by default the first two of the file): the
goals reconstructed in every round under B and in none under A (stable gains),
the reverse (stable losses), the goals reconstructed in some rounds only under
A or B (intermittent), the prover CPU seconds of each (a run shared by tied
configurations counts for each) and the median CPU seconds of each on the
outputs that both prove (status Theorem or ContradictoryAxioms).
--summarize prints the summary of a runs.tsv.

A failed step stops the run with the output of the failing command.  The same
command continues a run that failed or was interrupted: it keeps the problems
of each configuration, the prover runs, the replays and the rounds that are
complete.  OUT/run.txt holds the commit of this checkout and the options of
the run, and a rerun with another commit or other options (but for --jobs and
--compare) starts again.  Nothing else is compared: remove OUT after a change
of the corpus or of the installed plugin at the same commit.  An OUT with
anything else in it than a run writes is refused.

Example, the defaults against seven switches of the plugin unset:

  make -C tools
  mkdir /tmp/lists
  ./prepare-corpus.sh stdlib-regression --modules Lists --work-dir /tmp/lists
  { echo defaults; printf unset; for switch in InversionGuardOmission \\
      InversionSimplification MutualFixpoints IndexTerms AppliedTyping \\
      LocalFacts OwnerRetention; do printf ' Unset Hammer %s.' $switch; done
    echo; } > /tmp/configs.txt
  ./run-configs.py --corpus /tmp/lists --configs /tmp/configs.txt --out /tmp/run \\
      --sample 50 --cap 20 --seed 1 --jobs 12 --compare unset defaults
  ./run-configs.py --summarize /tmp/run/runs.tsv --compare unset defaults"""

import argparse
import concurrent.futures
import csv
import glob
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

EVAL = Path(__file__).resolve().parent
HOOK = re.compile(rb' hammer_hook "([^"\n]*)" "([^"\n]*)"\.')
SZS = re.compile(r"^[#%]?[ \t]*SZS[ \t]+status[ \t]+([A-Za-z]+)", re.M)
PROVED = ("Theorem", "ContradictoryAxioms")
BINARIES = {"eprover": ["eprover"], "vampire": ["vampire", "htimeout"],
            "z3": ["z3_tptp", "htimeout"], "cvc5": ["cvc5", "htimeout"],
            "cvc5max": ["cvc5", "htimeout"]}
# GNU time, by its path since the time of a shell is a keyword.
TIME = "/usr/bin/time"
COLUMNS = ["round", "configuration", "goal", "cell", "prover", "status",
           "cpu_seconds", "reconstructed"]
# The entries of the output directory of a run.
OUTPUTS = {"run.txt", "corpus", "configs", "rounds", "runs.tsv", "runs.tsv.new", "summary.txt"}
# The limit of the compilation of one file, and what a compilation in the mode
# reconstr gets in addition for each output it replays: twice the longest one
# replay takes, 2 * (1 + 8 * 5 + 5) = 92 seconds.  The replay runs the batch
# of pretactics for 1 s, then each of at most 8 batches of reconstruction
# tactics (5, and 3 of the legacy Reconstr when it is loaded) for the 5 s of
# ReconstrLimit in children, then the one that succeeded again in the parent.
COMPILE_SECONDS = 5400
REPLAY_SECONDS = 92


def fail(message):
    sys.exit(f"run-configs.py: {message}")


def run(argv, cwd=None, env=None):
    """Run ARGV; stop the run with its output, and the logs of the
    compilations make names as failed, when it fails."""
    result = subprocess.run([str(arg) for arg in argv], cwd=cwd, env=env, text=True,
                            errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        logs = re.findall(r": (logs/[^\]]+)\] Error", result.stdout)
        text = "".join(f"\n--- {cwd}/{log}:\n" + Path(cwd, log).read_text(errors="replace")
                       for log in logs if Path(cwd, log).is_file())
        fail(f"{' '.join(map(str, argv))} failed with status {result.returncode}:\n"
             f"{result.stdout}{text}")
    return result.stdout


# --------------------------------------------------------------------------
# The goals

def hooks(corpus):
    """Every hook call of the corpus as (file, name, match), the files in the
    byte order of their paths."""
    found = []
    for path in sorted(glob.glob("problems/**/*.v", root_dir=corpus, recursive=True)):
        text = Path(corpus, path).read_bytes()
        found += [(path, match.group(2).decode(), match) for match in HOOK.finditer(text)]
    return found


def goals(found, sample):
    """The names of the goals of the run: all, or the draw of SAMPLE, a
    tuple (N, C, S)."""
    names = set(name for _, name, _ in found)
    if sample is None:
        return names
    target, cap, seed = sample
    # A name is a goal of the file of its first hook only, see copy_goals.
    first = {}
    for path, name, _ in found:
        first.setdefault(name, path)
    order = [(path, name) for name, path in first.items()]
    random.Random(seed).shuffle(order)
    drawn, per_file = set(), Counter()
    for path, name in order:
        if len(drawn) >= target:
            break
        if per_file[path] < cap:
            drawn.add(name)
            per_file[path] += 1
    if len(drawn) < target:
        fail(f"{target} goals asked, but only {len(drawn)} can be drawn under a cap of {cap} per file")
    return drawn


def copy_goals(corpus, found, names, intros, dest):
    """Write to DEST the files of the goals NAMES without any other hook, and
    the .conf files of the corpus: the file of each goal, by name."""
    first = {}
    for path, name, match in found:
        first.setdefault(name, (path, match.start()))
    kept = {first[name] for name in names}
    goal_file = {}
    for path in dict.fromkeys(path for path, _, _ in found):
        def rewrite(match):
            if (path, match.start()) not in kept:
                return b""
            goal_file[match.group(2).decode()] = path
            if intros:
                return b" assert_succeeds (intros;" + match.group(0)[:-1] + b")."
            return match.group(0)
        text = HOOK.sub(rewrite, Path(corpus, path).read_bytes())
        if path in goal_file.values():
            (dest / path).parent.mkdir(parents=True, exist_ok=True)
            (dest / path).write_bytes(text)
    for path in glob.glob("problems/**/*.conf", root_dir=corpus, recursive=True):
        (dest / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(Path(corpus, path), dest / path)
    return goal_file


# --------------------------------------------------------------------------
# The configurations

class Config:
    def __init__(self, name, prefix, vernacular):
        self.name, self.vernacular = name, vernacular
        self.env = dict(os.environ)
        if prefix:
            prefix = Path(prefix).resolve()
            self.env["PATH"] = f"{prefix / 'bin'}:{self.env.get('PATH', '')}"
            self.env["OCAMLPATH"] = ":".join(filter(None, [str(prefix), self.env.get("OCAMLPATH")]))
            self.env["COQFLAGS"] = f"-coqlib {prefix / 'coq'}"


def read_configs(path):
    configs = []
    for line in Path(path).read_text().splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        name, _, rest = line.strip().partition(" ")
        prefix = None
        if rest.startswith("prefix="):
            prefix, _, rest = rest[len("prefix="):].partition(" ")
        if not re.fullmatch(r"\w[\w.-]*", name) or name in (c.name for c in configs):
            fail(f"{path}: a configuration name that is not a word or not unique: {name}")
        configs.append(Config(name, prefix, rest.strip()))
    if not configs:
        fail(f"{path}: no configuration")
    return configs


def make(work, mode, cells, target, jobs, timeout, env, files=None):
    """Compile the files of WORK (or FILES of them) with the hook in MODE on
    CELLS, with the rule TARGET of eval/Makefile."""
    (work / "coqhammer.opt").write_text(f"{mode}\n{' '.join(cells)}\n")
    shutil.rmtree(work / "logs" / target, ignore_errors=True)
    run(["make", "-f", EVAL / "Makefile", "-j", jobs, target, f"COMPILE_TIMEOUT={timeout}",
         *([f"FFILES={' '.join(sorted(files))}"] if files is not None else [])],
        cwd=work, env=env)


def problem_suffix(prover):
    return ".smt2" if prover in ("cvc5", "cvc5max") else ".p"


def generate(config, out, cells, provers, jobs):
    """Make the problems of the goals under CONFIG, in
    OUT/configs/NAME/cells/CELL, unless an earlier run made them."""
    work = out / "configs" / config.name
    if (work / "cells").is_dir():
        return
    print(f"generating {config.name}", flush=True)
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(out / "corpus", work)
    if config.vernacular:
        run([sys.executable, EVAL / "tools" / "insert-committed-preamble.py", work / "problems"],
            env=dict(config.env, COQHAMMER_HOOK_PREAMBLE=config.vernacular))
    make(work, "gen-atp", cells, "atp", jobs, COMPILE_SECONDS, config.env)
    made = sorted(path.name for path in (work / "atp" / "problems").glob("*"))
    (work / "atp" / "cells").mkdir()
    for cell in cells:
        generated = work / "atp" / "problems" / cell
        if not any(generated.glob("*.p")):
            fail(f"no problem of the cell {cell} under {config.name}; the hook made: {' '.join(made)}")
        for path in generated.glob("*.p"):
            for suffix in set(map(problem_suffix, provers)):
                if not path.with_suffix(suffix).is_file():
                    fail(f"missing problem {path.with_suffix(suffix)} under {config.name}")
        generated.rename(work / "atp" / "cells" / cell)
    # Last, so that cells/ is there only when it is complete.
    (work / "atp" / "cells").rename(work / "cells")
    shutil.rmtree(work / "atp")


# --------------------------------------------------------------------------
# The rounds

def prove(work, prover, goal, atp_time):
    """Run PROVER on the goal with the rule of eval/atp/Makefile, unless an
    earlier run did: its SZS status and its CPU seconds."""
    problem = work / "i" / "f" / f"{goal}{problem_suffix(prover)}"
    output = work / "o" / prover / f"{goal}.p"
    timing = work / "t" / prover / f"{goal}.time"
    timing.parent.mkdir(parents=True, exist_ok=True)
    log = ""
    # The timing is written once the prover is done, so the output is complete
    # when there is one.
    if not (output.is_file() and timing.is_file() and timing.stat().st_size > 0):
        output.unlink(missing_ok=True)
        # In a session of its own, a prover does not get the Ctrl-C that stops
        # the run, which would cut its output short: it ends by its limit.
        log = subprocess.run(
            [TIME, "-f", "%U %S %e", "-o", timing, "make", "-s", "-f", EVAL / "atp" / "Makefile",
             f"TIM={atp_time}", "FFILES=", f"o/{prover}/{goal}.p"], cwd=work, text=True, errors="replace",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True).stdout
        if not output.is_file():
            fail(f"no output of {prover} for {problem}:\n{log}")
    status = SZS.search(output.read_text(errors="replace"))
    user, system, elapsed = map(float, timing.read_text().splitlines()[-1].split())
    # htimeout dies with the prover that it kills, so nothing collects the CPU
    # time of such a run and the user and system times are 0.
    cpu = user + system if status else elapsed
    return (status.group(1) if status else "none"), cpu, log


def run_round(number, configs, goal_names, goal_file, args, out):
    """Round NUMBER: run the provers, replay the proofs, and return the rows."""
    shift = (number - 1) % len(configs)
    order = configs[shift:] + configs[:shift]
    groups = []
    for cell in args.cells:
        for goal in sorted(goal_names):
            for suffix in set(map(problem_suffix, args.provers)):
                tied = defaultdict(list)
                for config in order:
                    problem = out / "configs" / config.name / "cells" / cell / f"{goal}{suffix}"
                    if problem.is_file():
                        tied[problem.read_bytes()].append(config.name)
                groups.extend((cell, goal, prover, members) for members in tied.values()
                              for prover in args.provers if problem_suffix(prover) == suffix)
    names = [config.name for config in order]
    jobs = sorted(((names.index(members[0]), args.cells.index(cell), args.provers.index(prover), goal),
                   cell, goal, prover, members)
                  for cell, goal, prover, members in groups)
    ties = sum(len(members) - 1 for _, _, _, members in groups)
    print(f"round {number}: order {' '.join(names)}; {len(jobs)} prover runs, "
          f"{ties} shared by a tied configuration", flush=True)
    for cell in args.cells:
        for name in names:
            work = out / "rounds" / f"r{number}" / name / cell / "i"
            work.mkdir(parents=True, exist_ok=True)
            if not (work / "f").is_symlink():
                (work / "f").symlink_to(out / "configs" / name / "cells" / cell)
    results = {}
    pool = concurrent.futures.ThreadPoolExecutor(args.jobs)
    try:
        futures = {pool.submit(prove, out / "rounds" / f"r{number}" / members[0] / cell, prover, goal,
                               args.atp_time): (cell, goal, prover, members)
                   for _, cell, goal, prover, members in jobs}
        statuses, silent = defaultdict(set), {}
        for future in concurrent.futures.as_completed(futures):
            cell, goal, prover, members = futures[future]
            status, cpu, log = future.result()
            statuses[prover].add(status)
            # A prover killed at its limit is not broken.
            if status == "none" and cpu < args.atp_time:
                suffix = problem_suffix(prover)
                silent[prover] = f"{out}/rounds/r{number}/{members[0]}/{cell}/i/f/{goal}{suffix}:\n{log}"
            for name in members:
                results[name, goal, cell, prover] = (status, cpu, members[0])
    finally:
        pool.shutdown(cancel_futures=True)
    for prover, example in silent.items():
        if statuses[prover] == {"none"}:
            # The prover is broken: a rerun has to run it again.
            for timings in (out / "rounds" / f"r{number}").glob(f"*/*/t/{prover}"):
                shutil.rmtree(timings)
            fail(f"{prover} gave no SZS status on any problem, for one {example}")
    rows = []
    for config in order:
        replayed = replay(config, number, results, goal_file, args.cells, args.jobs, out)
        for goal in sorted(goal_names):
            for cell in args.cells:
                for prover in args.provers:
                    status, cpu, _ = results.get((config.name, goal, cell, prover), ("-", None, None))
                    rows.append({"round": number, "configuration": config.name, "goal": goal,
                                 "cell": cell, "prover": prover, "status": status,
                                 "cpu_seconds": "-" if cpu is None else f"{cpu:.2f}",
                                 "reconstructed": int((goal, cell, prover) in replayed)})
    return rows


def replay(config, number, results, goal_file, cells, jobs, out):
    """Replay the proofs of round NUMBER under CONFIG: the (goal, cell,
    prover) of the outputs reconstructed."""
    work = out / "configs" / config.name
    shutil.rmtree(work / "atp", ignore_errors=True)
    shutil.rmtree(work / "out", ignore_errors=True)
    replays = Counter()
    for (name, goal, cell, prover), (status, _, first) in results.items():
        if name == config.name and status in PROVED:
            dest = work / "atp" / "o" / f"{prover}-{cell}" / f"{goal}.p"
            dest.parent.mkdir(parents=True, exist_ok=True)
            source = out / "rounds" / f"r{number}" / first / cell / "o" / prover / f"{goal}.p"
            shutil.copyfile(source, dest)
            replays[goal_file[goal]] += 1
    if not replays:
        return set()
    done = work / f"out-r{number}"
    if not done.is_dir():
        print(f"round {number}: replaying {sum(replays.values())} proofs of {config.name}", flush=True)
        make(work, "reconstr", cells, "reconstr", max(1, jobs // 4),
             COMPILE_SECONDS + REPLAY_SECONDS * max(replays.values()), config.env, replays)
        (work / "out").rename(done)
    replayed = set()
    for path in done.glob("*/*.out"):
        if path.read_text(errors="replace").startswith("Success "):
            prover, cell = path.parent.name.split("-", 1)
            replayed.add((path.stem, cell, prover))
    return replayed


# --------------------------------------------------------------------------
# The summary

def summarize(rows, compare=None):
    configs = list(dict.fromkeys(row["configuration"] for row in rows))
    rounds = sorted({int(row["round"]) for row in rows})
    cells = list(dict.fromkeys(row["cell"] for row in rows))
    goals = {row["goal"] for row in rows}
    done = defaultdict(set)   # (configuration, round, cell or None) -> goals
    cpu, statuses = Counter(), {}
    for row in rows:
        key = (row["configuration"], int(row["round"]))
        if row["reconstructed"] == "1":
            done[key + (None,)].add(row["goal"])
            done[key + (row["cell"],)].add(row["goal"])
        if row["cpu_seconds"] != "-":
            cpu[row["configuration"]] += float(row["cpu_seconds"])
            statuses[row["configuration"], int(row["round"]), row["goal"], row["cell"],
                     row["prover"]] = (row["status"], float(row["cpu_seconds"]))
    header = "".join(f"\tround {r}" for r in rounds)
    lines = [f"goals reconstructed, of {len(goals)}", f"configuration{header}"]
    lines += [config + "".join(f"\t{len(done[config, r, None])}" for r in rounds) for config in configs]
    lines += ["", f"goals reconstructed per cell, of {len(goals)}", f"configuration\tcell{header}"]
    lines += [f"{config}\t{cell}" + "".join(f"\t{len(done[config, r, cell])}" for r in rounds)
              for config in configs for cell in cells]
    if compare is None and len(configs) >= 2:
        compare = configs[:2]
    if compare:
        a, b = compare
        if a not in configs or b not in configs:
            fail(f"--compare: no configuration {a if a not in configs else b} in the runs")
        hits = {config: Counter(goal for r in rounds for goal in done[config, r, None])
                for config in (a, b)}
        gains = sorted(g for g in goals if hits[b][g] == len(rounds) and hits[a][g] == 0)
        losses = sorted(g for g in goals if hits[a][g] == len(rounds) and hits[b][g] == 0)
        intermittent = [g for g in goals if 0 < hits[a][g] < len(rounds) or 0 < hits[b][g] < len(rounds)]
        both = [(statuses[key][1], statuses[(b,) + key[1:]][1]) for key in statuses
                if key[0] == a and statuses[key][0] in PROVED
                and statuses.get((b,) + key[1:], ("",))[0] in PROVED]
        lines += ["", f"{b} against {a}",
                  f"stable gains: {len(gains)}", *(f"  {g}" for g in gains),
                  f"stable losses: {len(losses)}", *(f"  {g}" for g in losses),
                  f"intermittent: {len(intermittent)}",
                  f"prover CPU seconds: {a} {cpu[a]:.1f}, {b} {cpu[b]:.1f}",
                  f"median CPU seconds on the {len(both)} outputs proved under both: "
                  + (f"{a} {statistics.median(x for x, _ in both):.2f}, "
                     f"{b} {statistics.median(y for _, y in both):.2f}" if both else "-")]
    return "\n".join(lines) + "\n"


def read_rows(path):
    with open(path, newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


# --------------------------------------------------------------------------

def describe(args):
    """The commit and the options that a run has to share with an interrupted
    one to continue it."""
    commit = run(["git", "rev-parse", "HEAD"], cwd=EVAL).strip()
    options = {name: str(value) for name, value in vars(args).items()
               if name not in ("out", "jobs", "compare", "goals", "summarize")}
    options["corpus"] = args.corpus.resolve()
    options["configs"] = "\n" + args.configs.read_text()
    return f"commit: {commit}\n" + "".join(f"{name}: {value}\n" for name, value in options.items())


def open_output(out, inputs, description):
    """Keep the output directory OUT of a run with the same DESCRIPTION, or
    else create it anew.  OUT may not hold one of the INPUTS or entries that no
    run writes."""
    if any(out in (path, *path.parents) for path in map(Path.resolve, inputs)):
        fail(f"--out {out} contains the corpus or the configurations file")
    if out.is_dir():
        others = {entry.name for entry in out.iterdir()} - OUTPUTS
        if others:
            fail(f"--out {out} is not the output of a run: it contains {min(others)}")
        if (out / "run.txt").is_file():
            if (out / "run.txt").read_text() == description:
                print(f"continuing the run in {out}", flush=True)
                return
        elif any(out.iterdir()):
            fail(f"--out {out} is not the output of a run: it has no run.txt")
        shutil.rmtree(out)
    out.mkdir(parents=True)
    (out / "run.txt").write_text(description)
    (out / "corpus").mkdir()


def main():
    parser = argparse.ArgumentParser(
        usage="%(prog)s --corpus DIR --configs FILE --out OUT [options]\n"
              "       %(prog)s --corpus DIR --goals [--sample N --cap C --seed S]\n"
              "       %(prog)s --summarize TSV [--compare A B]",
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--corpus", type=Path, metavar="DIR", help="a work directory of prepare-corpus.sh")
    parser.add_argument("--configs", type=Path, metavar="FILE", help="the configurations file")
    parser.add_argument("--out", type=Path, metavar="OUT", help="the output directory")
    parser.add_argument("--goals", action="store_true", help="print the names of the goals of the run and stop")
    parser.add_argument("--summarize", type=Path, metavar="TSV", help="print the summary of a runs.tsv")
    parser.add_argument("--compare", nargs=2, metavar=("A", "B"))
    parser.add_argument("--sample", type=int, metavar="N")
    parser.add_argument("--cap", type=int, metavar="C")
    parser.add_argument("--seed", type=int, metavar="S")
    parser.add_argument("--cells", nargs="+", default=["knn-32", "knn-128", "knn-1024"],
                        help="premise selector and count pairs (default: %(default)s)")
    parser.add_argument("--provers", nargs="+", choices=list(BINARIES), default=list(BINARIES),
                        help="(default: %(default)s)")
    parser.add_argument("--atp-time", type=int, default=10, help="seconds (default: %(default)s)")
    parser.add_argument("--rounds", type=int, default=3, help="(default: %(default)s)")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2),
                        help="(default: half the CPUs, %(default)s)")
    parser.add_argument("--intros", action="store_true",
                        help="run the hook on the goals with their hypotheses introduced")
    args = parser.parse_args()
    if args.summarize:
        print(summarize(read_rows(args.summarize), args.compare), end="")
        return
    sampling = (args.sample, args.cap, args.seed)
    if None in sampling and sampling != (None, None, None):
        parser.error("give all of --sample, --cap and --seed, or none")
    if args.corpus is None or not args.goals and (args.configs is None or args.out is None):
        parser.error("give --corpus with --goals, or --corpus, --configs and --out")
    found = hooks(args.corpus)
    names = goals(found, None if args.sample is None else sampling)
    if args.goals:
        print("\n".join(sorted(names)))
        return
    configs = read_configs(args.configs)
    unknown = [name for name in args.compare or [] if name not in (c.name for c in configs)]
    if unknown:
        fail(f"--compare: no configuration {unknown[0]} in {args.configs}")
    missing = [binary for prover in args.provers for binary in BINARIES[prover] + ["make", TIME]
               if shutil.which(binary) is None]
    if missing:
        fail(f"not on PATH: {' '.join(sorted(set(missing)))}")
    start = time.monotonic()
    out = args.out.resolve()
    open_output(out, [args.corpus, args.configs], describe(args))
    goal_file = copy_goals(args.corpus, found, names, args.intros, out / "corpus")
    print(f"{len(names)} goals in {len(set(goal_file.values()))} files", flush=True)
    for config in configs:
        generate(config, out, args.cells, args.provers, args.jobs)
    runs = out / "runs.tsv"
    rows = read_rows(runs) if runs.is_file() else []
    for number in range(int(rows[-1]["round"]) + 1 if rows else 1, args.rounds + 1):
        rows += run_round(number, configs, names, goal_file, args, out)
        with open(out / "runs.tsv.new", "w", newline="") as stream:
            writer = csv.DictWriter(stream, COLUMNS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        os.replace(out / "runs.tsv.new", runs)
    summary = summarize(read_rows(runs), args.compare)
    (out / "summary.txt").write_text(summary)
    print(summary + f"wall time: {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
