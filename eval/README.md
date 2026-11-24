# CoqHammer evaluation

This directory evaluates the current CoqHammer checkout. The main entry point
is `evaluate.sh`; it builds the source tree containing `eval/` and installs it
in `eval/_installs/current` before running an evaluation.

## Quick start

Run all commands from this directory. `N` is the number of parallel jobs.

```bash
# Smoke test one committed corpus
./evaluate.sh sample --corpus stdlib-regression -j N

# Evaluate a prepared library in problems/
./evaluate.sh library N [your.mail@mail.com]

# Explore extraction configurations
./evaluate.sh screening -j 4 --tim 5

# Run the complete extraction evaluation for the current configuration
./evaluate.sh confirmation -j 4 --tim 10
```

Use `./evaluate.sh --help` for the unified interface. The screening and
confirmation modes also accept the options printed by their individual help
commands. They create resumable checkpoints under `results/` and write
summaries and provenance under `artifacts/` after a complete run.

The confirmation grid runs all seven full corpora (`stdlib-regression`,
`dependent-stdlib`, `stdpp`, `color-vector`, `dependent-slice`,
`equations-examples`, `external-equations`); run `./install-external-libs.sh`
first to install the libraries and build the Coq-Equations checkout that some
of them need. The script keeps the Rocq and dune of the switch as they are: it
holds their installed versions in every install and refuses a plan that would
upgrade or rebuild them. Do not install these libraries with a bare
`opam install` or `opam pin add`, which may upgrade Rocq instead.

The standard evaluation uses the prepared source files in `problems/`. The
full extraction confirmation evaluates seven corpora:

- `stdlib-regression`: built from the installed Rocq standard library. The
  installed library ships a `.glob` beside every `.v`, which is all `coqnames`
  needs to place the `hammer_hook` calls, so this needs no stdlib rebuild.
  The default slice is `Arith Bool Vectors Lists NArith`, about 1200 goals
  across 40 files; change it with `--stdlib-modules` or `STDLIB_CORPUS_MODULES`;
- `dependent-stdlib`: dependent modules from the installed Rocq standard
  library;
- `stdpp`: built from the installed `rocq-stdpp` library;
- `color-vector`: built from the installed CoLoR vector modules;
- `dependent-slice`: committed dependent elimination, finite map, and
  well-founded recursion fixtures;
- `equations-examples`: built from the configured Coq-Equations checkout;
- `external-equations`: built from the installed `rocq-equations` library, or
  from a checkout passed with `--external-source /path/to/Coq-Equations`. See
  `corpora/external-equations/CANDIDATES.md` for how it was chosen.

The extraction screening grid intentionally uses only the three committed
sample corpora `stdlib-regression`, `dependent-slice`, and
`external-equations`; it is an option sweep, not the seven-corpus confirmation.

Generating the corpora from the installed libraries keeps them in step with the
Rocq the evaluation actually runs against, instead of committing a snapshot
that silently drifts. Pass `--sample-corpus` to use the small committed smoke
wrappers instead; those are for dry runs in minimal images, not for evidence.

Jobs default to a pool sized from the core count and capped so the concurrent
ATP processes fit in available memory. `EVAL_JOBS` pins it, and
`EVAL_MEMORY_PER_JOB_MB` / `EVAL_RESERVE_MB` tune the memory model; `-j`
overrides all of them.

## Preparing a library

If the library is not already prepared, use these steps before
`./evaluate.sh library N`:

1. Place its sources, including all `*.v` files, in `problems/`.
2. Build the helper tools:

   ```bash
   (cd tools && make)
   ```

3. Fix logical prefixes from the `problems/` directory:

   ```bash
   ../tools/fixreqs.sh prefix
   ```

   Replace `prefix` with the library's Coq logical prefix. The command updates
   `Require`, `Require Import`, and `Require Export` statements for files found
   in `problems/`.

4. Compile the library and create its `.glob` files:

   ```bash
   make -j N init
   ```

   Fix any source files that do not compile.

5. Insert `hammer_hook` calls:

   ```bash
   (cd problems && ../tools/mkhooks.sh)
   ```

   Inspect and adjust the generated sources if necessary.

6. Check the hooked files:

   ```bash
   ./check.sh N
   ```

   Errors are recorded in `check.log`.

`make clean-problems` removes generated files when the preparation needs to be
repeated. The lower-level commands used by `evaluate.sh library` are
`gen-atp.sh`, `atp/run-provers.sh`, `run-reconstr.sh`, and `gen-stats.sh`.

## Frozen goal lists

`frozen/` holds the goal lists and the cells of the paired evaluation, which
do not change; its README says how to prepare each list. After
`prepare-corpus.sh`, `tools/keep-hooks.py LIST` deletes from `problems/` the
hooks of the goals a list does not name, and
`tools/keep-hooks.py --sample N --cap C --seed S` draws such a list.

## The hook

Each `hammer_hook "<prefix>" "<name>"` call on a goal that is a proposition
reads, every time it runs, the first line of `coqhammer.opt` in the current
directory, which the scripts write before compiling the corpus; on a goal
that is not a proposition the hook does nothing and reads no file. When it
cannot read `coqhammer.opt`, as when the file is missing, the call warns and
does nothing; the step `init` of the harness compiles the corpus without
the file. The line names the mode:

- `check` does nothing;
- `gen-atp` writes, for each cell, the problem
  `atp/problems/<cell>/<name>.p` with its provenance sidecar `<name>.prov`
  and its selection metadata `<name>.meta`;
- `reconstr` replays, for each cell and each prover (`vampire`, `eprover`,
  `z3`, `cvc4`), the output `atp/o/<prover>-<cell>/<name>.p` when it
  reports `Theorem` or `ContradictoryAxioms`, reading it in the prover's
  format, and writes `Success` or `Failure`, with the name and
  `<prover>-<cell>`, to `out/<prover>-<cell>/<name>.out` unless that file
  exists;
- `prove` tries `Tactics.fcrush` and writes `Success` or `Failure`, with the
  name, to `out/<name>.out` unless that file exists.

Each replay and each proof attempt runs in a child process. A replay that
stops on an error writes no `.out` file; `prove` writes `Failure` before it
starts and replaces it on success.

A cell is a premise selector with a number of premises, written
`<selector>-<count>`: `knn` or `nbayes`, with 32, 64, 128, 256 or 1024. The
hook uses all ten unless `COQHAMMER_HOOK_CELLS` is set to a blank-separated
list of some of them, such as `knn-32 knn-128 knn-1024`; `gen-atp` and
`reconstr` then use exactly those, `gen-atp` in the given order and
`reconstr` in the reverse order.

A configuration the hook rejects makes the call fail, and with it the
compilation of the file, in every mode: an unknown mode, a first line of
other words, an empty first line or an empty `coqhammer.opt`, and a value of
`COQHAMMER_HOOK_CELLS` with a name outside the ten, a repeated name or no
name at all. A missing `coqhammer.opt` only warns, as above.

The line `<mode> intros` selects the introduced mode, for any of the four
modes. The hook then runs `intros` and the mode's action on the goal as a
user sees it after `intros`, so that the lemma's hypotheses reach the
problem as axioms of their own rather than inside the conjecture (a variable
`x` as `$_typeof_<x>`, a proof `h` as `<h>`, and a `let` of the goal as a
local definition `$_def_<x>` with its `$_typeof_<x>`), and restores the goal
afterwards: the proof script after the hook runs on the goal as stated.
`intros` chooses the names of the hypotheses after the goal, its context,
the global environment at the hook (a `Definition H` before the lemma makes
it name a hypothesis `H0`) and options such as `Mangle Names`, so the names
of an output generated in this mode resolve when `reconstr intros` replays
it, provided both runs compile the same files with the same preamble. The
introduced mode writes to the same relative paths as the unintroduced one;
keep the runs of the two in separate working directories.

## Extraction configurations

`rebuild-config.sh` is an implementation helper used by the grid commands.
`current` builds exactly the option values committed in
`src/plugin/coq_transl_opts.ml`. The one controlled variant used to understand
the current translator is `dependent-types-off`, which builds
`opt_dependent_types=false`: the translation as it was before dependent types
were handled.

Every build then validates the prefix it installed: the shared
`tests/plugin/singleton_premises.v` probe is translated with the plugin just
installed, and the emitted axioms must agree with the configuration -- the
collapsed singleton-elimination equations when dependent types are handled,
none of them when they are not. A stale artifact fails the rebuild instead of
being measured under the label it was asked for.

Configuration builds restore `coq_transl_opts.ml` after installation.
Each build wipes its install prefix first, so `--prefix` is accepted only for a
dedicated install directory: outside the checkout or under `eval/_installs`,
and, if it already exists, carrying the `.coqhammer-eval-prefix` marker an
earlier `rebuild-config.sh` run wrote for that path. A prefix built before the
marker existed, or one that was moved or copied, is refused; remove it by hand
(`rm -rf PREFIX`) and rebuild it.
To inspect the available names:

```bash
./rebuild-config.sh --list
```

The screening run evaluates `current` together with these variants. The
confirmation run evaluates only `current`, including ATP generation,
reconstruction, and consistency checks across all standard premise-selector
and prover combinations.

Every complete grid writes `provenance.env` beside its summary. Checkpoints
are reused only when their source commit, installed package, configuration,
corpus content, scripts, and applicable timeout settings still match. Each
per-file Rocq phase (`init`, `check`, ATP generation, and confirmation
reconstruction) is supervised with `--compile-timeout SEC` (600 by default).
On expiry the supervisor sends TERM to the compilation process group, waits the
fixed `--compile-timeout-grace SEC` (10 by default), then sends KILL and reports
the source file and phase with exit status 124. Generation checkpoints from
before compile supervision are rejected. Regeneration retains downstream ATP
results, but reuses each only when its recorded input hash still matches the
newly generated problems.

Of everything a run produces, only the artifacts of a grid whose numbers the
branch actually claims are tracked: `summary.tsv`, `analysis.md`,
`provenance.env`, and the README beside them. The rest — `results/`,
`problems/`, `logs/`, `_external/` — is ignored. The line is not source versus
output but reproducible versus not. Checkpoints and generated problems come
back by rerunning; a summary does not, since it depends on four external ATPs,
pinned external libraries, and timeout-bound prover runs that never repeat
exactly. A summary is therefore evidence about one commit rather than build
output, and it is committed so that `provenance.env`'s `repository_commit` and
the numbers it vouches for share a single history — checkpoints are keyed by
label, so once a grid is rerun that history is the only surviving record of the
previous one.

The tracked grid artifacts are the ones cited by branch claims.
`artifacts/extraction-confirmation` carries the full-grid consistency and
reconstruction measurements. `artifacts/extraction-screening` carries the
indexed-families extraction-option sweep, and `artifacts/premise-screening`
carries the premise-selection definitional-slot sweep and its non-standard
measurement policy. `artifacts/indexed-families-comparison` is a compact,
cross-commit report derived from workspace-local baseline/candidate snapshots;
it retains their digests and common-key statistics without committing the
large attempt tables. `artifacts/indexed-families-ablation` compactly records
the two corrected option-off screening cells rerun after the
ablation-boundary fix. Screening or
comparison output not cited by the branch is rerun rather than tracked.
`summary.tsv` and `analysis.md` are marked `linguist-generated` in
`.gitattributes` so review collapses them; regenerate grid output through the
harness rather than editing it.

The confirmation run also checks that the translated axioms stay consistent: it
replaces each conjecture with `$false` and expects no refutation. Those axioms
include the goal's own hypotheses, so a vacuously true lemma is refutable no
matter how faithful the translation is — stdlib's `Nat.testbit_neg_r`, proved
by `inversion H` from `n < 0`, is one. The check therefore runs against the
curated list in `corpora/<corpus>/consistency-lemmas.txt`, whose entries no
prover refuted when the list was made, with the translation of that time; the
header of each list says how it was made, most by keeping the lemmas that E
prover and Vampire both judged satisfiable. That verdict is not re-established
for a later translation, and where it was looked for with the translation the
lists of `frozen/` were frozen with, on the 13 `dependent-slice` entries at 10 s
and on the problems of the two stdlib tuning lists of `frozen/` at 30 s,
neither prover reached it (`frozen/README.md`). The list is a sample across the
corpus modules, not an enumeration of it. A corpus with no such file is skipped
with a warning and left unchecked rather than reported as passing.

`tools/curate-consistency-lemmas.sh PROBLEM_DIR OUT [CURATE_TIM]` regenerates
such a list from a corpus's generated problems. It runs E prover and Vampire at
`CURATE_TIM` seconds, 10 by default, five times the 2 s at which the
confirmation run checks (`--consistency-tim`), so a lemma whose refutation is
merely slow cannot pass curation and then fire during a run. The lists of
`frozen/` are checked at `ATP_TIME`, 10 s, and were curated at 30 s
(`frozen/README.md`). Use it when adding a corpus or after a library update
changes which goals exist. Besides `OUT` (the kept lemmas) and `OUT.vacuous`
(the refuted ones), it writes `OUT.rows.tsv`, one row per candidate with the
sha256 of its rewritten problem, each prover's raw verdict and the outcome:
`KEEP`, `VACUOUS`, `NORESULT` or `MISSING`.
`--against OLDLIST` rechecks an existing list instead: the candidates are
exactly its entries, and an entry with no generated problem is reported as
`MISSING`. The list itself is never modified; dropping an entry is left to
whoever reads the rows. `--refuters "z3 cvc4"` adds the SMT solvers as
refuters only: a refutation by one of them makes the lemma `VACUOUS`, while
their failure to answer changes nothing. `--keep DIR` also keeps what the
rows were read from, the rewritten problems in `DIR/i/f/` and each prover's
outputs in `DIR/o/<prover>/`, which the script otherwise deletes with its
working directory; `DIR` must not exist yet, and its parent must. The
script creates `DIR` before any prover runs and removes it again when it
fails. A candidate whose problem has other than one conjecture, and a prover
target that left no output, stop the script with an error before it writes
anything.

The summarizers count `ContradictoryAxioms` as an ATP success alongside
`Theorem` and `Unsatisfiable`, and keep the statuses apart: in
`summarize-screening.py` and `summarize-confirmation.py` the `theorems` column
is the total of the three and `atp_<Status>` counts each; in
`summarize-premise-screening.py` the total is `solved_attempts` and the counts
are `solved_attempts_<Status>`. Reconstruction replays the `Theorem` and
`ContradictoryAxioms` outputs, as the plugin's hook does, and the confirmation
summary counts its candidates and successes by status as well
(`reconstructable_<Status>`, `recon_successes_<Status>`). `run-dry-sample.sh`
counts only the replayed outputs: its `theorems` is the total of
`theorems_Theorem` and `theorems_ContradictoryAxioms`. `tools/stat` counts in
`Thm` every success, including those a prover reports without an SZS status,
and the SZS successes once more in the columns `Theorem`,
`ContradictoryAxioms` and `Unsatisfiable`; with `-r`, whose reconstruction
outputs carry no SZS status, it has no such columns. All of them but
`tools/stat` read a status from the first line of the form `SZS status STATUS`,
optionally after a `#` or `%` in the first column, as the plugin does; the
Python tools share that grammar through `tools/szs_status.py`.

## Other tools

- `diff-transl-configs.sh CONFIG_A CONFIG_B [CONSTANT]` compares translation
  output for two current-tree configurations;
- `atp/run-provers.sh` runs the configured external ATPs directly;
- `tools/stat` computes ATP statistics from the generated output;
- `tools/classify-contradictory.py --prover PROVER PROBLEM.p PROBLEM.prov
  OUTPUT` attributes the core of a `ContradictoryAxioms` output to the goal
  and hypotheses (`context-dependent`) or to global declarations only
  (`global-only`, with a reproducer), or answers `unknown`. It reads the
  provenance sidecar `<name>.prov` that ATP generation writes beside each
  problem `<name>.p`, which names the bundles of every formula and records
  the problem's SHA-256; the script's header documents both. The origin
  `background` covers the fixed background axioms and the definitional
  axioms the TPTP writer adds (`$adef_`, `$tdef_`), those about a symbol of a
  hypothesis or of the goal included: such an axiom defines an arity variant
  or the type predicate of a symbol in terms of it, and no global or
  background axiom mentions a symbol of a hypothesis or of the goal or what
  the writer defines from it, so the axiom extends them conservatively and a
  contradiction among it and them is one of them alone. A global slice may
  therefore mention a local symbol through such a definition. The
  reproducer `<name>.global-slice.p` (and, with `--full-global-slice`,
  `<name>.full-global-slice.p`) is written to `--slice-dir`, the current
  directory by default, which is never to be the problem's directory: the
  harness would take a `*.p` there for a problem. The slice's name does not
  distinguish the provers or the cells of a goal, so the caller gives each
  prover and each cell its own `--slice-dir`.

External ATPs must be installed for screening, confirmation, and library runs.
CVC4 is given its time limit in milliseconds (`--tlimit`), but CVC4 1.8 does
not enforce `--tlimit` reliably, so `htimeout` remains the real limit.
