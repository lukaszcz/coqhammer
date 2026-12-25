# CoqHammer evaluation

This directory evaluates CoqHammer: it counts the goals of a corpus that are
proved and reconstructed.

- `run-configs.py` compares configurations on a corpus;
- `check-consistency.py` checks that the translated axioms are not refutable;
- `evaluate.sh` runs a smoke test, or evaluates a library that you prepared.

Run all commands from this directory. The external ATPs must be installed.

## Quick start

`N` is the number of parallel jobs.

```bash
# Smoke test one committed corpus
./evaluate.sh sample --corpus stdlib-regression -j N

# Evaluate a prepared library in problems/
./evaluate.sh library N [your.mail@mail.com]
```

`evaluate.sh` first builds this checkout and installs it in
`eval/_installs/current`.

## Comparing configurations

```bash
make -C tools
mkdir /tmp/lists
./prepare-corpus.sh stdlib-regression --modules Lists --work-dir /tmp/lists
cat > /tmp/configs.txt <<EOF
defaults
no-local-facts Unset Hammer LocalFacts.
EOF
./run-configs.py --corpus /tmp/lists --configs /tmp/configs.txt --out /tmp/run \
  --sample 50 --cap 20 --seed 1 --jobs N
```

Each line of the configurations file is a name and the vernacular that sets the
configuration up. With `prefix=DIR` after the name, the configuration uses the
plugin installed in `DIR` (see [Plugin builds](#plugin-builds)); the others use
the installed plugin. `OUT/runs.tsv` gets the result of every prover run and
`OUT/summary.txt` the counts of reconstructed goals. `./run-configs.py --help`
describes the options and the output.

To continue a run that failed or was interrupted, run the same command again.
It continues when the commit of the checkout and the options (other than
`--jobs` and `--compare`) are the same, and otherwise starts again, deleting the
earlier results. It does not notice a changed corpus or a plugin rebuilt at the
same commit: remove `OUT` then.

## Corpora

`prepare-corpus.sh CORPUS --work-dir DIR` prepares one of these corpora:

- `stdlib-regression`: built from the installed Rocq standard library. The
  installed library ships a `.glob` beside every `.v`, which is all `coqnames`
  needs to place the `hammer_hook` calls, so this needs no stdlib rebuild.
  The default slice is `Arith Bool Vectors Lists NArith`, about 1200 goals
  across 40 files; change it with `--modules` or `STDLIB_CORPUS_MODULES`;
- `dependent-stdlib`: dependent modules from the installed Rocq standard
  library;
- `stdpp`: built from the installed `rocq-stdpp` library;
- `color-vector`: built from the installed CoLoR vector modules;
- `dependent-slice`: committed dependent elimination, finite map, and
  well-founded recursion fixtures;
- `equations-examples`: built from the configured Coq-Equations checkout;
- `external-equations`: built from the installed `rocq-equations` library, or
  from a checkout passed with `--source /path/to/Coq-Equations`. See
  `corpora/external-equations/CANDIDATES.md` for how it was chosen.

`./install-external-libs.sh` installs the libraries and builds the
Coq-Equations checkout that some of them need.

Generating the corpora from the installed libraries keeps them in step with the
Rocq the evaluation actually runs against, instead of committing a snapshot
that silently drifts. `stdlib-regression`, `dependent-slice` and
`external-equations` also have a small committed sample (`--sample`), which is
for smoke tests, not for evidence.

## Consistency check

```bash
echo defaults > /tmp/defaults.txt
./run-configs.py --corpus /tmp/lists --configs /tmp/defaults.txt --out /tmp/full \
  --cells knn-32 --provers eprover --atp-time 1 --rounds 1 --jobs N
./check-consistency.py /tmp/full/configs/defaults/cells/knn-32 \
  corpora/stdlib-regression/consistency-lemmas.txt
```

`check-consistency.py` replaces the conjecture of each listed lemma by
`$false`, runs E and Vampire, and fails if one of them finds a refutation. It
checks the listed lemmas that the directory has problems for, so generate them
without `--sample`, as here. With the corpus prepared above, these are the
lemmas of `Lists`; prepare the corpus without `--modules` to check the whole
list.

The axioms include the goal's own hypotheses, so a vacuously true lemma is
refutable no matter how faithful the translation is; stdlib's
`Nat.testbit_neg_r`, proved by `inversion H` from `n < 0`, is one. Hence the
curated lists, `corpora/CORPUS/consistency-lemmas.txt`, which are samples
across the modules of each corpus.

`./check-consistency.py DIR --curate` prints such a list: the lemmas of `DIR`
that neither prover refutes in a longer time than the check gives them. Use it
when adding a corpus or after a library update changes which goals exist.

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

## Plugin builds

`./rebuild-config.sh CONFIG --prefix DIR` builds this checkout and installs it
in `DIR`, by default under `eval/_installs`.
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

## Published results

`artifacts/` holds the results of earlier evaluations that the choice of the
defaults rests on. Each is evidence about one commit and is not updated: prover
runs with a time limit never repeat exactly. Several were produced by grid
scripts that have since been removed; to repeat one, check out the commit that
its `provenance.env` names. All other output (`results/`, `problems/`, `logs/`,
`_external/`) is ignored by Git.

## Other tools

- `diff-transl-configs.sh CONFIG_A CONFIG_B [CONSTANT]` compares translation
  output for two current-tree configurations;
- `atp/run-provers.sh` runs the configured external ATPs directly;
- `tools/stat` computes ATP statistics from the generated output.
