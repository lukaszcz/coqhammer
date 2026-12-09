# CoqHammer evaluation

This directory evaluates the current CoqHammer checkout.

Defaults of the translation are decided with the paired runner,
`run-paired-eval.sh`, and its summarizer, `tools/summarize-paired.py`, on the
goal lists of `frozen/`: see "The paired runner" and "Summarizing a paired
run". `evaluate.sh` and the grids it drives, `run-screening-grid.sh` and
`run-confirmation-grid.sh`, remain for the evaluation of a whole library
prepared in `problems/` (`library`), the screening of extraction options on
the committed sample corpora (`screening`), and the confirmation of the
current configuration on the seven full corpora, with its consistency checks
(`confirmation`); see "Extraction configurations". `evaluate.sh` builds the
source tree containing `eval/` and installs it in `eval/_installs/current`
before running an evaluation.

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
`prepare-corpus.sh --work-dir DIR` writes the corpus to `DIR/problems`
instead of `problems/`, for a working copy of its own; the paired runner
prepares each arm so.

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
  name, to `out/<name>.out` unless that file exists;
- `census` writes `census/<name>.tsv`, the header line and the goal's row of
  counts (see "The goal census" below), replacing an earlier file of that
  name; it selects no premise and writes no problem.

Each replay and each proof attempt runs in a child process. A replay that
stops on an error writes no `.out` file; `prove` writes `Failure` before it
starts and replaces it on success.

A cell is a premise selector with a number of premises, written
`<selector>-<count>`: `knn` or `nbayes`, with 32, 64, 128, 256 or 1024. The
hook uses all ten unless `COQHAMMER_HOOK_CELLS` is set to a blank-separated
list of some of them, such as `knn-32 knn-128 knn-1024`; `gen-atp` and
`reconstr` then use exactly those, `gen-atp` in the given order and
`reconstr` in the reverse order.

Some options of `hammer` the hook fixes for its own work, whatever the file
or an arm's preamble sets: `gen-atp` and `census` run with `Hammer
Blacklist` off and `Hammer FilterProgram`, `Hammer FilterClasses` and
`Hammer FilterHurkens` on, and `gen-atp` selects the premises of a cell
with `Hammer PredictMethod` set to the cell's selector (`"knn"` or
`"nbayes"`) and `Hammer Predictions` to its count. When the call ends,
normally or by an error, these six options have again the values they had
before it, so the proof after the hook sees the file's values. A preamble
that sets one of them changes no problem and no census row: an evaluation
arm is never defined by one of these options.

A configuration the hook rejects makes the call fail, and with it the
compilation of the file, in every mode: an unknown mode, a first line of
other words, an empty first line or an empty `coqhammer.opt`, and a value of
`COQHAMMER_HOOK_CELLS` with a name outside the ten, a repeated name or no
name at all. A missing `coqhammer.opt` only warns, as above.

The line `<mode> intros` selects the introduced mode, for any of the five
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

### The goal census

The mode `census` counts, for each goal, what in its statement and context
a rule about indexed families or a local fact about a hypothesis could act
on. It populates the definitions as `gen-atp` does, with the goal, its
hypotheses and the accessible definitions, and reads every term there: after
the conversion, so an equation and the logical connectives and quantifiers
are formers of first-order logic, never an inductive, and no field counts
them. The declarations are read through the classification of the erasure
(`src/plugin/coq_erasure.ml`), so the census and the translation agree on
what an informative index, a saturated occurrence, a class and a head
reduction are; `src/plugin/goal_census.ml` holds the definitions.

The goal's hypotheses are every entry of its context, an assumption or a
local definition, and every binder of the prefix of products of its
statement, a variable or a premise, each at its type. The prefix is peeled
syntactically, unfolding nothing. A hypothesis is in a family when its type,
after the budgeted head reduction, is an exactly saturated application of
the family; a type that mentions a family below its head, such as
`P (ev n)` or `forall m, ev m`, puts it in none. A hypothesis counts at most
once in a field.

An occurrence is an application node `I a1 ... ak` (k may be 0) whose head
is an inductive, anywhere in the statement, binder types included, in the
type of a context entry or in the body of a local definition, read as it is,
without reduction. Nested occurrences count each.

An index position of a family is informative when the index there is a
term: its type is neither a proposition nor a sort (the erasure's
`term_index_mask`, a refinement of its informative-index mask, which also
holds a sort-typed position informative). A term is constructor-headed when
its budgeted head reduction is a saturated application of a constructor of
an inductive that is not `Prop`-sorted; an index is read as that reduction
leaves it, so a redex it does not reduce, such as a primitive projection of
a record literal, is not constructor-headed. The constructor positions of a
family are its informative positions at which the result index of some
constructor is constructor-headed.

| field | what it counts |
|:---|:---|
| `goal` | the hook's name of the goal |
| `families` | the inductives with an occurrence or a hypothesis in them that have an informative index position |
| `ctor_headed_families` | those of them with a constructor position |
| `hyp_pred` | the hypotheses in a `Prop`-sorted family with a constructor position |
| `hyp_data` | the hypotheses in a family with a constructor position that is not `Prop`-sorted, when the classification gives `CRegular` at the hypothesis's parameters |
| `hyp_pred_at_ctor`, `hyp_data_at_ctor` | those of `hyp_pred` and `hyp_data` with a constructor-headed actual index at a constructor position |
| `hyp_single_ctor` | the hypotheses in a family of `families` with exactly one constructor, under the condition of `hyp_data` for a data family |
| `compound_params` | the occurrences with all parameters given of which one declared with a sort as its type is an application |
| `expanded_in_term_position` | the arguments of an application not headed by a logical former that are a saturated occurrence classified as an enumeration, a subset or empty; a binder's type is no argument |
| `poly_pred_tyvar` | the occurrences of a `Prop`-sorted inductive with all parameters given of which one declared with a sort as its type is a variable, bound or of the context |
| `prop_as_type_param` | the occurrences with all parameters given of which one declared with `Type` or `Set` as its type is a proposition |
| `errors` | the items that could not be read: the statement, a context entry, a hypothesis, an occurrence, an argument, the scan of a term, an inductive's declaration, once per goal, after which nothing of that inductive counts, and an inductive's constructors, once per goal, after which the inductive counts only in `families` |

The strata overlap. An applied proposition as a type parameter, as in
`list (ev 2)`, counts in both `compound_params` and `prop_as_type_param`,
but an equation there, as in `list (a = a)`, only in `prop_as_type_param`,
since an equation is not an application in the converted term (a lowered
connective, as in `list (True /\ True)`, is one, and counts in both); and a
parameter whose type is `Prop`, a sort, instantiated with an application, as
in `pw (ev 2) 0` for `Inductive pw (P : Prop) : nat -> Prop`, counts in
`compound_params` and not in `prop_as_type_param`.

Each item that cannot be read counts as zero and adds one to `errors`, so
every count of a row with errors is a lower bound, relative to the verdict
of the classification: a data hypothesis counts when it reports `CRegular`,
which is also its answer when the classification itself fails, the
translator's own fallback. A goal whose context cannot be read at all gets
a row with nothing counted and one error. The mode never fails the
compilation.

The second set of fields is read from the translation of the goal's
declarations, with `Hammer PredicatePatternRules`, `Hammer
DataPatternRules` and `Hammer LocalFacts` set for the census's own work,
through the functions whose results `Hammer_spec_cover` and the decision
log print. Each part is read from a translation state of its own, begun as
a problem's is; then the three switches and the counts of
`Hammer_spec_stats` are again as they were before the call, and the
translation state is cleared, so that a problem of `gen-atp` after a census
in one process is the problem it is without the census. The limits of
`Hammer_spec_limits` are read as the file set them. A census writes
nothing to the decision log (`COQHAMMER_STAGE_R_LOG`), which it empties
while it runs and then restores.

The fields of the second set follow `errors`:

- `family_covers`, for each family of `families`, an entry: its cover,
  eligible or not, with the reason, and the leaves below the root and the
  rules of their candidates;
- `local_facts`, for each hypothesis of the goal, innermost first, an
  entry: the decision on its local fact, with the hypotheses registered as
  for a problem. `record=full` or `record=common` is that decision for the
  hypothesis alone; a written problem keeps one fact where several proof
  hypotheses give the same one, up to the names of the bound variables
  (`without_repeated_facts` of `coq_transl.ml`), so these entries are an
  upper bound on the local facts a problem holds;
- `mutual_blocks`, for each fixpoint block of a constant that the
  statement or the context mentions directly, an entry: its components; a
  block that only the body of another definition reaches is not reported;
- `spec_errors`, the items of the second set that could not be read: a
  cover, a block, a hypothesis whose translation
  raises or makes no decision, and the whole set, once, when it cannot be
  read at all. The hypotheses are translated one by one, with all of them
  registered as for a problem. One whose own translation raises, such as a
  local definition whose body cannot be converted, is an error, and the
  others are still decided. Every hypothesis admitted to a family also
  reads the local equalities of the context, from the types of all the
  local assumptions: where one of those types cannot be converted, as that
  of `e : a = [| 0 | 0 |]` with a primitive array, each such hypothesis is
  an error, and only the hypotheses refused before, such as one in no
  family, are decided. This is what the translation of a problem does: it
  translates every hypothesis and stops at the first that raises, so a
  goal with a hypothesis that raises has no problem written, and the
  decisions reported beside it are those of no problem.

An entry is a name, then its fields `|<key>=<value>`; the entries of a field
are separated by commas. A list in a value is separated by `/`, `-` for
none; a list of reasons gives each reason with its number,
`<reason>:<n>`, in byte order.

The entry of a family is `eligible=no` and `reason=` the reason the cover
gives (`not an inductive`, `no inversion`, `empty`, `subset`, `enum`,
`singleton`, `no index`, `no stable index`), and nothing else; or
`eligible=yes` and:

- `sort`, `prop` for a `Prop`-sorted family and `data` for a data family,
  as the translation classifies the declaration for its inverse and its
  rules (`Hammer PredicatePatternRules` against `Hammer
  DataPatternRules`);
- `leaves`, the leaves below the root: a leaf is the root when each of its
  targets is a variable; where the work stopped before the root was
  visited, the root is the only leaf and `leaves` is 0, with the stop
  `work` in `stops`; and `survivors`, the constructors surviving at each
  leaf below the root;
- `emitted`, the rules emitted, and `omitted`, the reasons of the others:
  `side axiom`, `no simplification`, `says nothing`, `recursion` (the
  emission conditions of `Hammer_spec_cover`);
- `stops`, the reasons of the leaves not split for a bound: `depth`,
  `size`, `clauses`, `work`;
- `solved` and `weaker`, summed over the emitted leaves and, at each, over
  its survivors: `solved`, the fields of the survivor that its match at
  the leaf's targets solves, whatever the solution; `weaker`, of those
  whose solution is not a bare variable, the fields whose guard the rule
  states at a type that mentions such a solved field and that a
  computation at the solution might strengthen, as `T n` might at `n :=
  S k` (`weaker guards` of `Hammer_spec_template`, at the leaf instead of
  at the informative index formals). A field solved by a variable has its
  type at that variable, which computes no further than at the field. The
  local facts of the hypotheses are instances of the same branches and are
  not counted here, nor apart.

The entry of a hypothesis is `record=-` when it could not be read, and
nothing else, and otherwise the fields of its line `local_fact` in the
decision log:

- `family`, the family of its type, `-` where the type is not admitted;
- `record`, `full`, `common` or `none`;
- `reason`: for `common`, why there is no full record (`survivors`, `no
  simplification`, `size`, `clauses`, `estimate`); for `none`, why the
  type is not admitted (`not a local assumption`, `not a family`, `no
  inversion`, `empty`, `subset`, `enum`, `singleton`, `arity`, `states
  nothing`, `type index`, `no index`), `work`, or why the first layer has
  no fact: `says nothing`, `layers`, or `<reason>; no common conjunct`,
  `<reason>; common size`, `<reason>; common clauses` or `<reason>; common
  estimate`, where `<reason>` is a reason of `common`; for `full`, empty, or
  `chain <bound>` where the bound `layers`, `work`, `size`, `clauses` or
  `estimate` stopped its chain;
- `layers`, the layers of its chain, `-` without a fact;
- `equalities`, the local equalities its layers consulted.

With `intros`, the binders the hook introduces are hypotheses too.

The entry of a block is its constants, sorted and separated by `/`, with
`components`, its components, `with`, those that are constants, and
`without`, the others.

A goal gets no row when it is not a proposition, on which the hook reports
`Goal not a proposition.` and does nothing, as in every mode, or when the
hook did not run on it, because its file failed to compile or was not
compiled. The two are told apart in the log of the `check` compilation of
the goal's file `problems/<file>.v`, which the recipe below writes to
`logs/check/<file>.log` in the result directory: the notice `Goal not a proposition.` follows the hook's
`Processing theorem <goal>...` there, and a goal the hook did not reach has
no `Processing theorem` line.

The row is one line of TAB-separated fields, in the order of the tables and
of the header line. A list of families is their names, sorted in byte order
and separated by commas, and empty when there is none; a name holds no
blank, TAB or comma. The counts are natural numbers. A row of the first set
alone, the counts, has a header line of the first thirteen names.

`tools/goal-census.py` reads the rows. The rows of a list are those of a
result directory named as the list, without `.txt`: the directory the
corpus was compiled in, which holds `census/`. The script knows a directory
by the last component of the path it is given, made absolute without
resolving symbolic links, so `.`, `..` and a trailing slash name the
directory they lead to, and a symbolic link named as a list stands for its
target whatever the target's name.

```bash
work=DIR/tuning-dependent-slice   # an absolute path
mkdir -p "$work"
./prepare-corpus.sh dependent-slice --work-dir "$work"
(cd "$work" && "$OLDPWD/tools/keep-hooks.py" "$OLDPWD/frozen/tuning-dependent-slice.txt")
echo census > "$work/coqhammer.opt"
make -C "$work" -f "$PWD/Makefile" COMPILE_SUPERVISOR="$PWD/tools/rocq-compile-supervisor.sh" -k check
tools/goal-census.py --frozen frozen "$work" [RESULT_DIR...]
tools/goal-census.py --collect "$work"
```

Run so in `eval/`, as the paired runner prepares and compiles an arm; the
list's first line gives its arguments of `prepare-corpus.sh`.

`--frozen` prints Markdown: for each list and for the groups `tuning-*` and
`heldout-*` of the lists given, the number of goals listed and with a row,
the number of distinct `families` and `ctor_headed_families`, and the number
of goals with each count above 0; the populations `N_pred`
(`hyp_pred_at_ctor > 0`), `N_data` (`hyp_data_at_ctor > 0`) and `N_local`
(`hyp_pred_at_ctor + hyp_data_at_ctor + hyp_single_ctor > 0`); and the
listed goals without a row, with the two causes above, and the rows with
errors, which still count. A row of a goal the list does not name is
ignored and counted apart. Beside each population it gives how many of its
goals get what the population is for: of `N_pred`, a rule of a family with
`sort=prop`, of `N_data`, a rule of a family with `sort=data`, and of
`N_local`, a local fact, full or common; and how many have the first set
alone. One more line gives the goals that get any rule or local fact. From
the rows with the second set it gives the families with a cover, those not
eligible by reason, those with a leaf below the root, the leaves, the
survivors and the rules emitted, the rules omitted and the leaves not split
by reason, the totals of `weaker` and `solved` over the families with a
cover, the hypotheses with a full, a common or no local fact, by reason,
the blocks and their components, and the rows with errors in the second
set. A family is known by its name, with the fields of its first row in
the byte order of the goals and then of the lists, and counts once in a
list or a group; a goal in two lists of a group counts once in each, with
its row of that list. A row with the first set alone counts in none of
these measures, as absent, not as zero, and the number of such rows is
given. The script rejects a row whose entries lack a field or hold a value
outside its words: `eligible` `yes` or `no`, `sort` `prop` or `data`,
`record` `full`, `common`, `none` or `-`.
`--collect` prints the rows of one directory as one TSV, the header first
and the rows in the byte order of the goals; the rows must all have the
second set or all lack it, and a refusal names a few goals of each kind.
The script's header gives the failures.

## The paired runner

`run-paired-eval.sh` compares arms, versions of the translation, on the goals
of a frozen list: it generates the problems of every arm and runs every
prover on every problem, in rounds, recording what each run answered and the
CPU time it took; then it replays every output of every round through the
hook, in each arm's own configuration, recording what was reconstructed and
what the compilations cost.

```bash
./run-paired-eval.sh --list frozen/LIST.txt --arms ARMS.tsv --out DIR \
    [--rounds R] [--cells "knn-32 ..."] [--provers "eprover ..." | --provers light] \
    [--atp-time T] [--mode plain|intros] [--jobs N] [--only-generate] \
    [--external-arm NAME=SRC ...]
```

The cells, the provers, the time limit `T` in seconds and the number of
rounds default to `CELLS`, `PROVERS`, `ATP_TIME` and `ROUNDS` of
`frozen/cells.env`; `--provers light` takes `PROVERS_LIGHT`. `--jobs N` is
the number of cores the run may load: it bounds the compilation jobs of a
generation and the provers run at once, and the replay stage, whose
compilations load several cores each, compiles `N / 4` files at once,
rounded down, at least one (see "Reconstruction"). By default it is the
number of physical cores the runner may run on: the distinct
`topology/thread_siblings_list` among the CPUs of its affinity mask under
`/sys/devices/system/cpu`, or the number of CPUs where that cannot be read.
Hardware threads are not cores: two prover runs on the two threads of one
core share it, and neither gets the time limit's worth of a core. `--jobs` is
bound to the result directory (see below), since the measured times of a
directory are comparable only under one load.
`--mode intros` generates the problems with `gen-atp intros` and replays them
with `reconstr intros` (see "The hook"); the mode is bound to the result
directory by the manifest, so a `plain` and an `intros` run never share a
directory and their `out/` trees never mix. `--only-generate` stops after the
generation.

`ARMS.tsv` has one arm per line, four TAB-separated fields, the last three
possibly empty; blank lines and lines beginning with `#` are skipped:

- the name: letters, digits and `._+-`, and none of the names of the
  runner's own files in `DIR` (`manifest.json`, `list.txt`, `runs.tsv`,
  `replays.tsv`, `run.lock`);
- the preamble, vernacular that `prepare-corpus.sh` inserts after the Hammer
  import as `COQHAMMER_HOOK_PREAMBLE`, such as an option of the translation;
  it is taken without its leading and trailing blanks;
- an install prefix, absolute or relative to the root of the repository,
  such as `eval/_installs/ref-ba29cd0`: the arm is generated with the plugin
  installed there (`COQFLAGS=-coqlib PREFIX/coq` and `PREFIX/bin` first on
  `PATH`); empty for the plugin of the workspace switch;
- `legacy` for a prefix whose hook predates `COQHAMMER_HOOK_CELLS` and the
  provenance sidecars, or empty.

Each arm is generated once, with the run's environment and the arm's
preamble: in its own working copy `DIR/<arm>/work`, the list's first line
(`./prepare-corpus.sh ...`) prepares the corpus with `--work-dir`,
`tools/keep-hooks.py` keeps the hooks of the list, and `make atp` compiles it
with `gen-atp` and `COQHAMMER_HOOK_CELLS` set to the cells. The problems are
then moved to `DIR/<arm>/problems/`, and the hooked sources that replay them
are recorded in `DIR/<arm>/sources.tsv`; a problem whose goal has no hook in
the sources fails the generation. Every arm but a `legacy` or external one
must write a sidecar `.prov` beside each problem, or its generation fails.
The generation time recorded in the manifest is the wall and CPU time of the
whole compilation that writes the problems: Rocq's checking of the files,
premise selection and translation together, for all the cells; for a
`legacy` arm, for all the cells its hook writes. Each round then runs every
prover on every problem of every arm, with the command line of `atp/Makefile`
and the time limit `T`, and stores the output where the hook's `reconstr`
mode reads it. Round `r` takes the arms in their order rotated by `r - 1`:
round 1 in the order of the manifest, round 2 from the second arm on, and so
on, so that no arm always runs first; within a round, the runs of the first
arm in that order are started first, and those of an arm are ordered by cell,
prover and goal.

The generation is not repeated per round: the CPU time of an arm's
generation is measured once and enters its cost in every round. Within a
round the prover stage is arm-major: the runs of the first arm of the
round's order are started first, `--jobs` at a time, and those of the next
arm as they end, so two arms of a round run mostly one after the other, not
side by side, and the rotation alone varies which arm runs first. The cost
comparison of a pair therefore compares the capped CPU times of runs made
under the load of one invocation, but not at the same moments.

The result directory:

```text
DIR/manifest.json        settings, rounds, list, cells.env, arms, generations, invocations
DIR/list.txt             a copy of the list
DIR/runs.tsv             one row per cell of a round: a prover on a problem
DIR/run.lock             held by the invocation working on DIR, shared by readers
DIR/<arm>/problems/<cell>/<goal>.{p,prov,meta}
DIR/<arm>/problems.tsv   one row per problem
DIR/<arm>/generation.tsv one row per goal of the list and cell
DIR/<arm>/sources.tsv    one row per hooked source file; not for an external arm
DIR/<arm>/generation.log the commands of the generation and their output
DIR/<arm>/work/          the arm's working copy: problems/ and logs/atp/
DIR/<arm>/based-on       an external arm only
DIR/<arm>/round<r>/atp/o/<prover>-<cell>/<goal>.p   the prover's output
DIR/<arm>/round<r>/logs/<prover>-<cell>/<goal>.log  the log of the cell's runs
DIR/replays.tsv          one row per compilation of a source file in reconstr mode
DIR/<arm>/round<r>/out/<prover>-<cell>/<goal>.out   the result of the output's replay
DIR/<arm>/round<r>/logs/reconstr/<file>.log         the log of the file's compilations
DIR/<arm>/round<r>/replay-work/                     the compilations' working directory
```

`manifest.json` records:

- `settings`, which fix the meaning of the results: the sha256 of the list
  and of `frozen/cells.env`, the cells, the provers, the time limit, the mode,
  `jobs`, in `binaries` the identity of every binary the prover runs start
  (`eprover`, `vampire`, `z3_tptp`, `cvc4` and `htimeout`, those of the
  run's provers): the file its name resolves to on `PATH`, symbolic links
  followed, and its sha256, or `null` when it was not found (for a wrapper
  script the identity is that of the script itself, not of what it runs),
  and `harness_sha256`, one sha256 over the files of `eval/` that determine
  what a row means, `HARNESS_FILES` of `tools/paired_layout.py`: the runner,
  its layout and the modules they import, the preparation of the corpus
  (`prepare-corpus.sh` and the tools it runs, `keep-hooks.py`), the
  compilation (`Makefile`, `tools/rocq-compile-supervisor.sh`), the prover
  runs (`atp/Makefile`), their judgement (`grid-checkpoint-lib.sh`,
  `tools/szs_status.py`) and their measure (`tools/measure-cpu.py`). The
  corpora are not among them: the hooked sources of each arm are bound by
  its `sources.tsv`; and `libraries_sha256`, one sha256 over the installed
  Rocq libraries (`libraries_digest` of `tools/paired_layout.py`): of one
  line `<name>.<version>` per package of `packages` whose name begins with
  `rocq-` or `coq-`, the lines sorted in byte order, or `null` when
  `packages` is `null`;
- `harness`, the sha256 of each of those files by its path under `eval/`,
  so that a refusal names the files that differ;
- `packages`, the version of every package installed in the opam switch of
  the `rocq` the runner finds on `PATH`, by name: the prefix of the switch is
  the directory above that `rocq`'s `bin`, and the packages are the
  `installed` field of its `.opam-switch/switch-state`, which the runner
  reads without running `opam`; `null` when that file is absent or cannot be
  read. The problems of an arm are generated against the Rocq libraries of
  that switch (`rocq-stdlib`, `rocq-stdpp`, `rocq-color`, `rocq-equations`,
  ...), so their versions are bound to the directory. A `legacy` or prefix
  arm's own plugin is recorded in its `plugin`, below;
- `rounds`, the number of rounds of the run: the largest any command asked
  for;
- the path of the list and of `cells.env`, with whether each is tracked and
  unmodified (`tracked_unmodified`) when the directory is made;
- the definition of each arm, in arm order, with the record of its
  generation: the wall and CPU time, `coqhammer.opt`, `COQHAMMER_HOOK_CELLS`,
  `COQFLAGS`, the `COQHAMMER_*` variables of its environment, the commit,
  whether a tracked file of the worktree differed from it, the number of
  problems, and in `plugin` the identity of the plugin that generated it:
  Rocq's version string (`rocq --version`), its library directory
  (`rocq c $COQFLAGS -where`), the `predict` its `PATH` finds, and one sha256
  over the installed CoqHammer files: every file of `user-contrib/Hammer`
  under that directory (the `.vo`, `.glob` and `.v` of both packages), of the
  findlib directories `coq-hammer` and `coq-hammer-tactics` beside it (the
  plugins' `.cmxs`, their `META` and compiled interfaces), and that
  `predict`, with the parts it did not find listed in `missing`. An external
  arm's record has the digest of its source instead;
- each invocation, in `invocations`: its arguments, commit, whether a
  tracked file of the worktree differed from that commit, start, rounds and
  jobs. A row of `runs.tsv` or `replays.tsv` names the invocation that wrote
  it by its index there.

`problems.tsv` has the columns `goal`, `cell`, `sha256` (of the problem),
`prov_sha256` (of its sidecar `.prov`, or `absent`), `meta_sha256` (of its
selection metadata `.meta`, or `absent`), `bytes`, `formulas` (the
annotated formulas), `lifted_symbols` (the distinct fresh constants the
translation mints for a lifted subterm: `$_type_`, `$_lam_`, `$_fix_`,
`$_case_`, `$_let_`, `$_cast_` and `$_prop_`, read back from the writer's
names without their arity and type-predicate suffixes) and
`symbols_by_arity` (`<arity>:<count>` for each arity, blank-separated: the
distinct functors and constants of the formulas' bodies used at that arity,
or `-`). `tools/tptp_stats.py` says exactly what is counted.

`generation.tsv` has the columns `goal`, `cell`, `reason` and `notice`, one
row for every goal of the list and every cell, in the order of the list and
of the cells. It is written from the problems and from what the compilation
of each goal's file printed, `work/logs/atp/<file>.log`: the hook prints
`Processing theorem <goal>...` before a goal, `Parameters: <cell>` before the
problem of each cell, in the order of the cells, and stops the goal at the
first notice, a line beginning as the notices of a replay do (`Hammer error:
`, `Hammer failed: `, `CoqHammer bug: please report: `) or `Warning: `, the
hook's warning for a file it could not read or write. The reasons:

- `problem`: the problem is there;
- `not-a-proposition`: the hook printed `Goal not a proposition.`;
- `error`: the hook printed a notice of the translation at the cell, which
  `notice` holds (its first line, cut at 200 characters);
- `infrastructure`: the notice says that the infrastructure failed, not the
  translation: premise selection could not run (`Hammer error: Dependency
  prediction failed.`, `Hammer error: Predictor did not return advice.`), or
  the hook could not read or write a file (`Warning: `);
  `INFRASTRUCTURE_NOTICES` of `tools/paired_layout.py` holds the set;
- `not-attempted`: the hook did not reach the cell, stopped by the notice of
  an earlier cell, which `notice` holds;
- `unexplained`: no problem and nothing in the log that says why;
- `unknown`: a legacy arm whose log has no line of the goal;
- `absent`: an external arm's goal without a problem, as it has no
  generation.

A cell `infrastructure` or `unexplained` fails the generation: the command
stops with exit status 1, naming the first few, the arm is not generated,
and the next command generates it again. A translation error is a property
of the arm: its generation finishes, and the runner prints one line per arm
it generated, `arm A: N goals with a translation error; see
DIR/A/generation.tsv`. A legacy plugin prints the same lines, for its ten
cells. `paired_layout.py` reads the table (`read_generation`), and holds
the reading of the log (`goal_logs`, `generation_rows`).

`sources.tsv` has the columns `file` (a source file with a hook, under
`work/problems/`), `sha256` (of the file) and `goals` (the names of its
hooks, in the order of the file, separated by single blanks; a goal of a list
has no blank). Its files are those `tools/keep-hooks.py` reads,
`problems/**/*.v`, after the reduction to the list, when every hook is the
only hook of a goal of the list; each goal is in one file only.

`runs.tsv` has the columns `arm`, `round`, `cell`, `prover`, `goal`,
`problem_sha256`, `prov_sha256`, `output_sha256`, `status`, `cpu_seconds`,
`kind`, `source_arm` and `invocation`. `kind` is `run` for a prover run and
`tied` for a cell that copied a run of another arm, named by `source_arm`; a
run is its own source. `invocation` is the index in the manifest's
`invocations` of the invocation that wrote the row, the tie for a tied row;
the prover run of a tied row is that of its source's last row
(`run_invocation` and `same_invocation` of `paired_layout.py`). The output
hash, the status and the CPU time of a tied row are those of the source run,
and so is the stored output, a copy of it; its problem hash is equal to the
source's, and its `prov_sha256` is that of its own arm's sidecar, so that
every row names the files of its own arm. The status is the first SZS status
of the output, read as `tools/szs_status.py` reads it, or `none`.

A prover run is judged as the grids judge one (`grid-checkpoint-lib.sh`):
it has a result when its log, what `make` and the prover printed, shows no
crash or infrastructure error once the kills of the `htimeout` backstop and
Vampire's recovered strategy aborts are set aside
(`log_has_crash_or_error_ignoring_backstop_kills`), and its output is
complete (`atp_output_is_complete`: exactly one status line, naming a
terminal status, or an empty output from a prover under the `htimeout`
backstop, which found nothing within its time; an empty output from E is a
broken run). A run without a result is recorded `infrastructure-missing`,
with `-` for the output hash and the CPU time, and so is a run that could
not start (`make` or a binary of the prover not on `PATH`); no output of it
is stored. Its log, with its output when it left one, is appended to
`DIR/<arm>/round<r>/logs/<prover>-<cell>/<goal>.log`, which keeps every
attempt of the cell; so is the log of a run with a result that printed
anything. An `infrastructure-missing` cell is run again by every later
command, so a prover that breaks on a problem every time keeps the run
incomplete: that is deliberate, since a table must not count as an answer a
run that never gave one.

The tie rule: within a round, the cells of the arms whose problems for a
cell, a prover and a goal are byte-identical are run once. The arm that comes
first in the round's order runs, and the others are tied to its run. A
prover's answer depends on its problem only, so a tie records the answer the
arm would have got without spending the prover's time on it again; a tied
cell is not an independent sample, and its CPU time is that of the run it
copied. Only problems are compared: two arms whose sidecars differ while
their problems are equal are tied, and each row keeps its own sidecar hash.

A run is resumable: the same command after an interruption, by SIGINT, SIGTERM
or a failure, goes on where it stopped. The rows of `runs.tsv` are appended
one by one, and a cell counts as finished when its last row has a status
other than `infrastructure-missing` and the stored output is on disk with the
hash the row records; a tied cell also needs its source: the last row of the
source arm for the same round, cell, prover and goal must be a finished run
with the same problem and output hashes. Every other cell is run again, and
when a source is run again, the cells tied to it are tied again to the new
run. `paired_layout.py` holds this definition (`row_is_finished`) and that
of the cells a run is expected to hold (`expected_cells`, `completeness`).
SIGINT and SIGTERM stop the provers and the generation, process trees
included, and leave no partial row.

One invocation works on a result directory at a time: it holds an exclusive
lock on `DIR/run.lock` for its whole life, and a second one, or one started
while a reader such as `summarize-paired.py` holds a shared lock on it, exits
with status 2. On opening an existing directory the runner checks every
problem of every generated arm, its `.prov` and its `.meta`, against
`problems.tsv`, its `generation.tsv` against its problems, and every hooked
source against `sources.tsv` (hashing them all, at about a second per
gigabyte), and refuses the directory when one is missing or differs, naming
the first few; it then refuses it, naming the first few, when the last row
of an expected cell in `runs.tsv` records a `problem_sha256` other than the
sha256 that `problems.tsv` records for its problem, when a last row of
`runs.tsv` or `replays.tsv` names an invocation the manifest does not hold,
or when a result of a compilation recorded as compiled, whose outputs are
those its row records, does not name the goal and the output of its path
(`inconsistency` of `paired_layout.py`). A `manifest.json` that is not JSON
or lacks a field its readers use is refused as well (`read_manifest`), and
so is a directory of another layout of the runner, such as one whose
manifest has no `harness` or no `packages`, in one line. It refuses
a command whose settings differ from the recorded ones, a prover or
`htimeout` binary, the harness, `--jobs` and the installed libraries
included (a binary recorded as not found is recorded once found; a refusal
for the harness names the files that differ, one for the libraries the
packages added, removed or of another version), or which defines an arm of
the same name differently. An arm
is bound to its definition once its generation has finished: an arm whose
generation never finished takes the definition of the next command that
names it, and is dropped from the manifest, with its directory, by one that
does not.

The rounds are a property of the whole directory: every arm has the
directory's number of rounds. A command whose `--rounds` is below the
recorded number is refused. One above it extends every arm, and it must name
every arm the directory holds, generated, legacy and external alike; one
that leaves an arm out is refused before anything is written, naming the
arms it leaves out.

An arm added to the arms of a finished run, under a new name, is generated
and run alone: the arms already finished are not run again, and a cell of
the new arm whose problem is identical to that of a finished arm is tied to
that finished run. The new arm comes last in the manifest's arm order, which
the rounds rotate. Its prover runs are not paired in time with those of the
arms already there: they ran in another invocation, under the load of
another moment. This matters for the cost of an arm and for its results near
the time limit, not for its ties, which copy the runs of an arm already
there and are exact. `same_invocation` of `paired_layout.py` tells whether
the rows of two arms for a cell come from one invocation, a tied row
counting by its source's.
An arm left out of a later command stays in the manifest: it is not run, but
it is a source of ties and it counts for completeness.
An arm without a prefix is generated only with the plugin that generated
every finished arm without a prefix (the same Rocq version and digest);
otherwise the runner refuses it, since two builds are compared through arms
with an install prefix. An arm with a prefix carries the identity of its
own plugin.

`--external-arm NAME=SRC` adds an arm whose problems were made elsewhere:
`SRC/<cell>/<goal>.p`, with `.prov` and `.meta` where they exist, for each
requested cell. `SRC/based-on` names a generated arm of the run whose sources
in `DIR/<arm>/work` the problems stand for, and is copied to `DIR/NAME/`; a
problem whose goal has no hook in that arm's `sources.tsv` is a definition
error, and the arm is refused, its goals named. The problems are copied when
the arm is added, and `SRC` is needed only then: a later command checks the
copy like any arm's problems, refuses to resume when `SRC` still exists and
its problems changed, and goes on when `SRC` is gone.

A legacy arm is generated with all ten cells, since its hook ignores
`COQHAMMER_HOOK_CELLS`, and keeps only the requested ones; it writes no
sidecars, so its `prov_sha256` is `absent`, and `--mode intros` is refused
for it. Its problems of a cell are those of a generation of all ten cells.

The CPU time of a run, `cpu_seconds`, is the user and system time of every
process of the prover's command (`make`, its shell, `htimeout` and the
prover with all its children, including the processes `htimeout` kills at
its time limit), measured by `tools/measure-cpu.py` as a child subreaper.
`make` and the shell add about 0.01 s to each run. Each prover is given its
own limit of `T` seconds (for E, `--cpu-limit`), and `htimeout` kills
Vampire, Z3 and CVC4 after `T + 5` seconds of wall time, so a prover that
waits for a core under load can be killed after less than `T` seconds of CPU
time; keep `--jobs` at or below the number of physical cores, the default:
two prover runs on the two hardware threads of one core share that core, and
neither gets `T` seconds of a core's work before its wall-time limit. Two
limits keep a broken run from holding the runner: a process of the run still
alive 2 s after `make` has exited is killed, with the processes it leaves,
its time is counted, and the run's log says so; the run is then judged like
any other. And when `make` has not exited after `max(60, 6 T)` seconds of
wall time, the whole tree is killed and the cell is
`infrastructure-missing`. That backstop cannot fire on a healthy run: the
provers under `htimeout` end after `T + 5` s, and E, whose limit is CPU
time, needs about `k T` s of wall time when `k` runs share a core, so up to
six runs per core.

### Reconstruction

After the rounds, the same command replays the stored outputs through the
hook's `reconstr` mode (`reconstr intros` with `--mode intros`), round after
round. The outputs of an arm in a round are replayed once every cell of that
arm and round is finished; until then its compilations wait, and a later
command replays them. The same core is replayed in every arm, a tied one
included, since the arm's options can change reconstruction. The unit is the
compilation of one hooked source file, the smallest whose time can be
measured from outside, since the hook does not time a single replay: the
files of the arm's `sources.tsv` that have a goal with a problem in the arm.
Each is compiled with the `reconstr` rule of `eval/Makefile`, in the
environment the arm was generated in (its `COQHAMMER_HOOK_CELLS`, and for an
arm with a prefix its `COQFLAGS` and `PATH`). The working directory of a
round's compilations is `DIR/<arm>/round<r>/replay-work/`, made afresh for
every round: a `problems/` tree of symbolic links to the `.v` and `.conf`
files of the sources, so that Rocq writes the `.vo`, `.glob` and `.aux` files
beside the links, and two arms or two rounds never write to one directory;
links `atp` and `out` to the round's own `atp/` and `out/`, whence the hook
reads the outputs and where it writes its results; and `coqhammer.opt`. The
directory is removed when the round's compilations end or are interrupted.
Before a file is compiled, the results of its goals from an earlier attempt,
an interrupted one included, are removed from every directory of `out/`, so
that a result never mixes two compilations. The replays of an arm run with
the plugin that generated it, and those of an external arm with the plugin
that generated its `based-on` arm: when the plugin found in the environment
has another digest (`plugin` of the manifest), the command stops with an
error.

One compilation loads several cores: the hook runs the four tactics of each
batch of a replay at once, one process each (`Hhpartac.partac`), and a
compilation uses two to four cores as its workers end. So the replay stage
compiles `--jobs` / 4 files at once (`REPLAY_CORES` of `tools/paired_eval.py`),
rounded down, at least one, and the prover stage runs `--jobs` provers.
The compilations of a round are started by file, in the byte order of the
paths, and the arms of a file in the order of the round, so that the
compilations of one file in the different arms run side by side, under the
same load. The limits of a replay's batches are wall time, so a loaded
machine can change its result, from `Success` to `Failure` or from one
winning tactic to another (`strivial` for `sfirstorder`, say), even between
two arms with the same outputs.

What the hook writes to `out/<prover>-<cell>/<goal>.out`: `Success <goal>
<prover>-<cell> <tactic>` when an output that reports `Theorem` or
`ContradictoryAxioms` is reconstructed, and `Failure <goal> <prover>-<cell>`
when every tactic fails on it. It writes nothing for an output that reports
any other status (`GaveUp`, `Timeout`, none, an empty output) or that does
not exist, for a replay that stops on an error (such as a premise name that
does not resolve), for a replay whose process is killed, and for a goal that
is not a proposition, which has no problem. The directories
`out/<prover>-<cell>/` are made for every prover and cell whether or not a
result is written. The goal and the `<prover>-<cell>` of a result must be
those of its path: a result that names another is not one, and makes its
compilation infrastructure-missing (`parse_result`, `result_mismatches`).

What the compilation printed tells the replays apart. The hook prints
`Processing theorem <goal>...` for each goal, and `Reconstructing theorem
<goal> (<prover>-<cell>)...` at the start of each replay, in the process of
the replay; it runs the replays of a goal one after another, each in a child
process it waits for, so what is printed from one such line to the next
belongs to that replay. A replay that raises prints the hook's error notice
before its process exits without a result: a line beginning `Hammer error:
`, `Hammer failed: ` or `CoqHammer bug: please report: ` (the other errors,
a Rocq user error and a tactic error, print their bare message, which cannot
be told from other output, and count as unexplained below). The statuses a
plugin replays are those of `REPLAY_STATUSES` in `tools/szs_status.py`, and
`Theorem` only for a `legacy` arm (or an external arm based on one), whose
plugin is older than the `ContradictoryAxioms` status. `paired_layout.py`
reads the output (`replay_attempts`, `count_replays`).

An external arm has no sources of its own: it is replayed with the sources
and the environment of the arm its `based-on` names, against its own
outputs, and its results are stored under its own name.

`replays.tsv` has the columns `arm`, `round`, `file` (the source file, under
the sources' `problems/`), `inputs_sha256`, `outputs_sha256`, `status`,
`cpu_seconds`, `wall_seconds`, `replays`, `no_result` and
`unreplayed_contradictory` and `invocation` (as in `runs.tsv`). The inputs
of a compilation are the expected cells of its arm and round whose goal is a
goal of the file; every expected cell is an input of exactly one compilation
of its arm. Its rows are appended and read like those of `runs.tsv` (one
write each, made durable before the next; the last row of an arm, round and
file counts; a partial last line is dropped):

- `inputs_sha256`, what the compilation read: the sha256 of one line per
  input, in the byte order of the keys, `<cell> TAB <prover> TAB <goal> TAB
  <line> TAB <output_sha256> LF`, where `<line>` is the line of `runs.tsv`
  holding the input's last row (the header is line 1) and `<output_sha256>`
  its output hash. Every run of a cell and every tie appends a row, so a cell
  run again, or tied again, after the compilation changes the digest, even
  when its new output has the same bytes;
- `outputs_sha256`, what it wrote: the sha256 of one line per `.out` file of
  the file's goals in the round's `out/`, in byte order, `<prover>-<cell>/
  <goal>.out TAB <sha256> LF`;
- `status`: `compiled` when `make` exited with status 0 and every replay is
  accounted for: every input whose status the plugin replays has one
  `Reconstructing theorem` line, no other output has one, and every such
  line has a `.out` file or the hook's error notice. Otherwise
  `infrastructure-missing`: the compilation failed (a Rocq error, a
  configuration the hook rejects, the backstop below), a replay was skipped
  or never reached, a replay was killed, or the hook read an output the run
  did not give it; the log names the replays concerned. Such a row has `-`
  in every later column;
- `cpu_seconds`: the user and system time of the whole process tree of the
  compilation (`make`, the supervisor, Rocq, and the child process of each
  replay with the parallel workers of its batches), measured by
  `tools/measure-cpu.py`; `wall_seconds`: its wall time, both for the
  checking of the file and all of its replays together;
- `replays`, the number of `Reconstructing theorem` lines: in a finished
  row, the inputs whose status the plugin replays;
- `no_result`: the replays without a `.out` file whose part of the output has
  the hook's error notice: a result of the plugin on that output, not
  reconstructed;
- `unreplayed_contradictory`: the inputs with the status `ContradictoryAxioms`
  without a `Reconstructing theorem` line: the outputs of that status a
  legacy plugin leaves; for any other arm it is 0, since such an input not
  replayed leaves the row `infrastructure-missing`.

A result is read only when the row of its file is finished; in a finished
row, an input that was replayed and has no `.out` file is a `no_result`, and
one that was not replayed has a status the plugin does not replay. A
compilation is finished when its last row is `compiled`, every input is a
finished cell, and both digests are those of the inputs and of the `.out`
files as they are now: a cell run again or tied again, and a result lost,
added or changed, make the file be compiled again, in every arm concerned.
Every other compilation is done again by a later command, an
`infrastructure-missing` one included. `paired_layout.py` holds these
definitions (`expected_replays`, `count_replays`, `replay_is_finished`,
`completeness`). What the compilation printed, with `make`'s status and
output, is appended to `DIR/<arm>/round<r>/logs/reconstr/<file>.log` at
every attempt that ends. SIGINT and SIGTERM stop the compilations, process
trees included, and leave no row and no log.

A compilation has a wall-clock limit of 5400 s, the per-file limit of a
generation, which bounds Rocq's checking of a healthy file, plus 122 s for
each input: the hook bounds one replay by 1 s of pretactics and
`ReconstrLimit` (5 s by default) for each of at most twelve batches, 61 s,
and twice that allows a preamble that doubles `ReconstrLimit` and the
parent's replay of the winning tactic, which makes the proof term and which
the hook does not bound at all. The compilation supervisor of
`eval/Makefile` enforces it and says so in the log; the compilation is then
`infrastructure-missing`.

### Cells and the final line

`--cells` with a subset of the cells generates the problems of those cells
only, in the given order. A workspace arm writes the problem of a goal at a
cell, and its companions, as a function of that goal, cell and arm alone:
the other cells of the call, their order, the other goals of the list and
`--jobs` change none of their bytes. The problems of `knn-128` alone are
the `knn-128` problems of a generation of `knn-32 knn-128 knn-1024`, and a
list of some of a list's goals gets the problems the whole list gets for
them, so the files such a run writes match the record of the problems of
a whole frozen list, a `problems.tsv` made as `frozen/README.md` says
("Generating a list's problems"). A result directory is still bound to its
cells, since its results are those of its cells. A legacy arm's hook always
generates the ten cells, and in its problems the order of some formulas
depends on the problems it wrote before in the same compilation.

The final line says `paired run complete: DIR: ...` with status 0, or
`paired run incomplete: DIR: ...` with status 1: the cells not finished,
those `infrastructure-missing` with the first few named, the same for the
compilations, the arms not generated, and why the command stopped:
`interrupted; the same command resumes it`, `stopped by the error above` (a
one-line error on standard error, which a rerun mends only once its cause is
removed), or, after a run to its end, `the same command runs the unfinished
cells and compilations again`. A run is complete when every expected cell
and every expected compilation is finished. With
`--only-generate` it says `paired run generated: DIR` or names the arms not
generated. A command line or a result directory the runner refuses exits
with status 2 before anything runs.

### Summarizing a paired run

```bash
tools/summarize-paired.py DIR [--control A --candidate B] [--strata FILE]
```

prints the summary of a result directory as GitHub-flavoured Markdown on
standard output, in sections that can be pasted into a report as they are:
`Run` (with `Invocations`), `Endpoint` (with `By premise count` and the
diagnostic `By prover`),
with the pair `Pair`, `Intermittent differences`, `Unpaired goals` and
`Affected subset`, then `Extra goals`, with `--strata` `Strata`, then
`Diagnostics` (`ATP statuses`, `Reconstruction attempts`, `Generation time`,
`Generation reasons`, `Problems`, `Aggregate capped time`) and `Proof
assumptions`. The output is a
function of the directory, the options and `eval/frozen/cells.env`: tables
are in a fixed order, and it holds no time of day. `Run` prints `DIR`, and
`Strata` the strata file, as the command line gives them, so that a relative
path gives the same output on every machine. `Run` also gives, per arm, the
start of the digest of the plugin that generated it (from the manifest),
which identifies the build, and the runner's commit when it was generated.

`Run` states, as facts and not as refusals, since a smoke run legitimately
differs:

- whether the list is a frozen list: a file of a directory `eval/frozen`
  that was tracked and unmodified when the directory was made (`list` of the
  manifest, `tracked_unmodified`), named by its file name only; otherwise
  **not a frozen list**, and why;
- whether the run has the frozen configuration: its cells, provers, ATP
  limit and rounds compared with `CELLS`, `PROVERS`, `ATP_TIME` and `ROUNDS`
  of `eval/frozen/cells.env` (read as the runner reads it,
  `load_cells_env`), the cells and the provers in their order; otherwise
  **not the frozen configuration**, with each setting that differs, the
  run's value and that of `cells.env`;
- the versions of the `rocq-*` and `coq-*` packages of the manifest's
  `packages`, the installed libraries the directory is bound to, or that
  they were not recorded;
- per arm, in the columns `prover runs by` and `replays by`, the indices of
  the invocations whose rows the summary reads: those that ran the prover
  runs of its expected cells (`run_invocation`: a tied cell's by the last
  row of its source) and those that wrote the rows of its compilations
  (`invocation_of`).

`Invocations` counts the invocations of the manifest that wrote a row the
summary reads, the last row of an expected cell or the row of an expected
compilation, and gives each with its commit, its `jobs` and whether its
worktree was modified: a **modified** worktree had tracked files that
differ from the commit, which then does not identify the harness. With a
pair, it counts the cells of the goals of the list that both arms have, by
round, cell, prover and goal, whose prover runs were made by two
invocations (`same_invocation`), out of those cells: such cells are not
paired in time, which matters for the cost and for the results near the
time limit, not for the ties, which are exact by bytes; when there is none,
one line says that every cell of the pair was run in one invocation.

The summarizer reads the directory under a shared lock on `DIR/run.lock`,
which it opens read-only (`reading` of `paired_layout.py`), so that no run
changes it meanwhile; it writes nothing into `DIR` and creates nothing. A
directory without `run.lock` was not written by the runner, and one whose
lock a run holds is in use: both are refused. It reads `runs.tsv` and
`replays.tsv` once, and judges and uses the same rows. It checks the
directory as the runner does when it opens one (`inconsistency`): the
problems, their `.prov` and `.meta` against `problems.tsv`, each
`generation.tsv` against its problems, the hooked sources against
`sources.tsv`, the last row of every expected cell against the sha256 of its
problem in `problems.tsv`, the invocations the rows name, and the goal and
output that each result names against its path. It reads only a complete
directory, one of which the runner's final line says `paired run complete`
(`completeness`); an incomplete run is completed by rerunning the runner's
command, not summarized. Any other directory, a directory without
`manifest.json` or with one that is not JSON or lacks a field
(`read_manifest`), a missing arm directory or table, a `list.txt` whose
sha256 is not the manifest's, and a bad option or strata file are refused
with status 2 and one line on standard error naming what is wrong: for an
incomplete directory, the counts of unfinished cells and compilations and
the first few of them by key; for an inconsistent one, the first few files
or cells. `--control` and `--candidate` go together and name two different
arms of `DIR`; without them the summary has no pair, whatever the number of
arms. `tools/paired_summary.py` holds the reading and the terms below, for
every tool that summarizes such a directory.

Every number is read through the finished rows: the result of a cell of a
round is the last row of its cell in `runs.tsv` (a tied cell's status and
CPU time are those of the run it copied) and, for an output whose status the
arm's plugin replays, the result file of the replay that the finished row of
its compilation in `replays.tsv` accounts for: `Success`, `Failure`, or none,
a replay without a result. The goals are those of the list recorded in `DIR`
(`list.txt`), in its order; for a run made with a list of selected goals,
those goals. A legacy arm is labelled `reference` in every table (`old
(reference)`), and is in a pair only when `--control` or `--candidate` names
it.

- *Endpoint.* For each arm and round, the goals of the list with at least
  one `Success` among the outputs of every cell and prover of that round,
  over all goals of the list: goals without a problem (not propositions,
  failed translations), timeouts, failed reconstructions and replays without
  a result stay in the denominator. A goal with a problem in one arm only
  counts in that arm's endpoint alone. Each round is scored on its own, and
  no table holds a union of rounds. `By premise count` gives the same with
  the outputs of one cell only. `By prover`, a diagnostic and not the
  endpoint, gives it with the outputs of one prover only, over all cells,
  and, when the run's provers include more than `PROVERS_LIGHT` of
  `eval/frozen/cells.env`, with the outputs of those light provers only.
- *Pair.* The comparisons count the *paired goals*: the goals of the list
  with a problem in both arms, in some cell, or in neither; every goal of the
  list but the unpaired ones. A *stable gain* is a goal reconstructed in
  every round of the candidate and in no round of the control, a *stable
  loss* the reverse, for any number of rounds; an *intermittent difference*
  is any other goal whose rounds differ, listed with the round pattern of
  each arm (`010`: in round 2 only). The comparison is given over all cells
  and per cell. `Run` states this rule for the run's number of rounds beside
  the decision rule, which takes three paired rounds (3/3 against 0/3) and
  reruns its intermittent differences in one additional block of three
  rounds, run in a new output directory with the two arms and read on its
  own (see "The additional block of the decision rule"): with a number of
  rounds other than three, the stable differences of the summary are not
  those of the decision rule. Below the stable gains and losses, a
  sentence counts the unpaired goals reconstructed in every round of one arm
  and in none of the other, each way, so that a goal lost because an arm
  made no problem for it is seen beside the comparison.
- *Unpaired goals.* A goal of the list with a problem, in any cell, in one
  arm of the pair and in no cell in the other, listed with the cells that
  have one and the round pattern of each arm; `stable in` names the arm, if
  any, that reconstructs it in every round while the other reconstructs it in
  none. It stays in the denominator of both arms' endpoint, where the arm
  that has a problem may reconstruct it, and is left out of every comparison
  of the pair: stable gains and losses, intermittent differences, the
  affected subset and the comparison by stratum. The columns `control why`
  and `candidate why` give, for each arm, the reason of its
  `generation.tsv` at each cell without a problem, with its notice. A goal
  with a problem in both arms but in different cells is paired; it is listed
  below the table with the cells only one arm has and the other arm's
  reason at them, and is in the affected subset.
- *Affected subset.* The paired goals with at least one cell whose problem
  differs between the two arms, by the sha256 of `problems.tsv`, or that one
  arm only has; its size, the endpoint of both arms on it in each round, its
  stable gains and losses, and the number of byte-identical cells among the
  cells of goals of the list that both arms have.
- *Extra goals.* A goal that the list does not name but that has a problem
  (`problems.tsv`) or a prover row (`runs.tsv`) in some arm, with those arms.
  It is in no numerator, no denominator and no diagnostic. The runner itself
  makes none: every problem's goal must have a hook in the sources, which
  `keep-hooks.py` reduces to the list, and an external arm with a problem
  of another goal is refused; such a goal comes only from a directory that
  was edited.
- *Strata.* `--strata FILE` is a text file with a line per goal: its name,
  then one or more stratum labels, separated by TABs; blank lines and lines
  beginning with `#` are skipped. A goal is in every stratum it is labelled
  with; the goals of the list the file does not name form the stratum
  `unlabelled`, which is not a label of the file. A name that is not a goal
  of the list, a goal named twice, a line without a label and an empty or
  repeated label are errors. The summary gives the endpoint on the goals of
  each stratum per arm and round and, with a pair, its stable gains, losses
  and intermittent differences on the stratum's paired goals.

The diagnostics count the goals of the list only, and none is the endpoint:

- *ATP statuses*: per arm, cell and prover, the outputs of each status in
  each round, the first SZS status of the output or `none`, and the goals of
  the list without a problem in the cell;
- *Reconstruction attempts*: per arm and round, the replays (the outputs
  whose status the arm's plugin replays, each attempted once by a finished
  compilation: the `replays` column of `replays.tsv` when there is no extra
  goal), their `Success` and `Failure` results, those without a result
  (`no_result`), the rate of `Success` over the replays, and the
  `ContradictoryAxioms` outputs a legacy plugin leaves unreplayed;
- *Generation time*: the wall and CPU time of the whole compilation that
  writes an arm's problems, as the manifest records it: Rocq checking the
  files, premise selection and translation, for all cells together, and for
  a legacy arm all the cells its hook writes. A "translation time" of an
  arm is this number; no finer one is measured. An external arm has none;
- *Generation reasons*: per arm and cell, the goals of the list counted by
  the reason of the arm's `generation.tsv` (`problem` always, and every
  other reason that some arm has), and the goals with a translation error
  (`error`), per arm, with the cell and the notice. A goal without a
  problem stays in every denominator, whatever its reason: the reasons
  change no score;
- *Problems*: per arm and cell, from `problems.tsv`, the number of problems,
  their total bytes, the medians per problem of bytes, formulas, lifted
  symbols and symbols (summed over the arities), and the symbols by arity
  summed over the problems;
- *Aggregate capped time*: per arm and round, in CPU seconds, the
  generation's CPU time (the same in every round), plus the CPU time of
  every scheduled prover run capped at the ATP limit `T` (scheduled: every
  goal of the list, cell and prover of the run; a goal without a problem in
  a cell is charged `T` for each prover, a tied cell the CPU time of the run
  it copied, which its row holds), plus the CPU time of the round's
  compilations in `reconstr` mode (`replays.tsv`, which covers Rocq's
  checking of the files with the replays). The three parts and their sum are
  shown. The decision rule's cost comparison reads this sum. The `note` of a
  reference arm's rows says that its generation time covers every cell its
  hook writes, not only the cells of the run; that of an external arm, which
  has no generation of its own, that its sum is unknown. With a pair, the
  candidate's sum minus the control's is given per round, the number the
  cost rule compares, which asks for a reduction in every paired round; when
  an arm of the pair is a reference or an external arm, a sentence says
  instead that the sums are not comparable, and why.

*Proof assumptions*: the column `dep-only` counts, per arm and round, the
goals of the endpoint whose every `Success` of that round has a tactic with a
marker of dependent elimination: `dep: on` among its options. Such a proof
may rest on `eq_rect_eq` or `JMeq_eq`. The column records the tactic text,
not the axioms a proof uses: a marked proof may use no axiom, and an axiom
that comes in through a cited lemma carries no marker. `Print Assumptions` on a closed
proof is the check.

Checking that a directory is consistent and complete hashes every problem,
sidecar and hooked source, and every stored output, result and replay
digest, each file once (`hashing_each_file_once` of `paired_layout.py`):
about 60 µs per cell for the outputs, so a few seconds for a run of
three cells, four provers and three rounds of several arms on a list of 320
goals.

### The additional block of the decision rule

The decision rule's additional block reruns the intermittent differences of
a control and a candidate. It is run in a new output directory, with the two
arms concerned, the same list, cells, provers and time limit, and three
rounds, and is summarized on its own: the second block is read as a run of
its own, not merged with the first. Raising `--rounds` on the first
directory is not that block: it extends every arm of the directory, and the
runner refuses it for a command that names only some of them.

### Reading a run by kind of guard

```bash
tools/summarize-kinds.py DIR
tools/summarize-kinds.py DIR --differing --list LIST --out FILE
```

reads a complete result directory whose arms differ in the outer typing
guards of the inversion axioms (`$_inversion_<Ind>`), by the kind of the
guard: `sort` (`Type(A)`, `Set(A)`, `Prop(P)`), `product` (a function type),
`tyvar` (a value at a type variable, `t(x, A)`), `data` (a value at an
inductive type the problems hold the inversion axiom of), `opaque` (a value
at any other named type) and `expanded` (the expansion of a guard at an
enum, unit or subset type). An outer guard is an antecedent before the
guard of the axiom's subject, its last variable, which every arm keeps, as
it keeps the propositional premises. When the guard of the subject is
expanded, the guard of an index that solves a constructor argument of the
expansion is not an outer guard and is of no kind: every arm states it,
`sound` to `core`, since the axiom without it derives the guard of that
argument of every object. The arms are named by what their problem files
are:

- `sound`: every outer guard (`Unset Hammer InversionGuardOmission`);
- `null`: those of `sound`, written in reverse order in each axiom, an edit
  without meaning;
- `all`: no outer guard;
- `visible`: the guards of the kinds `sort`, `product`, `tyvar` and `opaque`;
- `keep-K`, for each kind `K`: the guards of kind `K` only;
- `core`, optional: the problems the plugin writes with its own omission
  (`Set Hammer InversionGuardOmission`), which hold no outer guard.

All but `sound` and `core` are usually external arms (`--external-arm`)
based on `sound`, whose problems differ from those of `sound` in the
inversion axioms only. The problems of `core` also differ from those of
`sound` in formulas that exist only for a guard, such as the axioms of a
lifted product type, and in the numbers of their lifted symbols. The arms
that *hold* the guards of a kind are `sound`,
`null`, `keep-K` and, for the four kinds above, `visible`; the others *lack*
them. A goal is reconstructed in an arm and a round as in the endpoint of
`summarize-paired.py`: at least one `Success` among the outputs of the
allowed cells of that round. Two arms compared in a scope take the replay
outcome of a round at a cell where their problems of the goal are
byte-identical (*tied*) as common to both: a success when either arm's
replay of that round at that cell reconstructs it. By the tie rule the
outputs of the provers at a tied cell in one arm are copies of those in the
other, but the replays are compiled in each arm, and a replay can time out
in one arm and not in the other; so the rounds of the two arms differ only
through the cells whose problems differ. The pairs so compared are `all`
and `keep-K` (gained, on the side of keeping, intermittent toward a gain,
and the columns of those two arms in following and in intermittent toward
following), `sound` and `core` (their columns in following and in
intermittent toward following) and `sound` and `null` (`Null against
sound`); the other arms of a follower's condition keep their own rounds.
A goal counts for a reading only when it is *paired* in the arms that
reading compares, as the comparison of a pair of
`summarize-paired.py` counts its paired goals: with a problem, in some cell,
in every one of those arms, or in none. The report counts, per kind `K`,
over all cells and with the outputs of each premise count alone:

- *affected*: the size of the affected subset of `keep-K` against `all` in
  the scope, as `summarize-paired.py` defines it, with the cells of the
  scope only: the goals paired in the two arms with at least one cell of
  the scope whose problem differs between them, by sha256 or present in one
  arm only. It is the population that the counts after it are read against;
- *gained by omitting it*: the goals paired in `all` and `keep-K` that are
  a stable gain of `all` against `keep-K`, reconstructed in every round
  under `all` and in none under `keep-K`; *on the side of keeping it*: the
  stable losses, the reverse;
- *follow it*: those on the side of keeping it that are paired in every arm
  of the reading (every arm above, `core` included when the directory has
  it), reconstructed in every round of every arm that holds the guards and
  in no round of any arm that lacks them;
- *attributed*: a goal gained, or on the side of keeping, of which at least
  one output that reconstructs it in the winning arm, in any round, allowed
  cell and prover of the scope, cites an inversion axiom that the problems
  of the two arms at that output's cell state differently, compared as
  `compare-inversions.py` compares them. Several outputs can reconstruct a
  goal, so one such output suffices; `Goals` shows, for every goal gained
  or on the side of keeping, `yes (K of N)` or `no (0 of N)`: `N` outputs
  of the winning arm reconstruct it in the scope, over its rounds, cells and
  provers, and `K` of them cite an inversion axiom that the two arms state
  differently. The names an output cites are read as
  `classify-contradictory.py` reads a core (`tools/prover_core.py`), with
  the status of the output; an output whose core cannot be read cites
  nothing, and is listed under `Unreadable cores`. When the other arm has
  no problem of the goal at the output's cell, there is no pair of problems
  to compare and the output attributes nothing; one that cites an inversion
  axiom so is listed under `Outputs without a pair of problems` when the
  goal is not attributed;
- *intermittent toward following*: a goal paired in every arm of the
  reading that does not follow `K`, reconstructed in more than half of the
  rounds of every arm that holds the guards and in fewer than half of those
  of every arm that lacks them; *intermittent toward a gain*: a goal paired
  in `all` and `keep-K` and not gained, reconstructed in more than half of
  the rounds under `all` and in fewer than half under `keep-K`.

A goal is gained, or on the side of keeping, only within the affected
subset of its kind and scope: outside it every cell of the scope is tied in
`all` and `keep-K`, or has no problem in either, and the rounds of the two
are the same. A goal whose own rounds differ between `all` and `keep-K`,
and agree with the replays at tied cells common to both, differs by
reconstruction alone, inside the affected subset or outside it: a goal
reconstructed under `all` at a tied cell and at a cell whose problems
differ, and in no round under `keep-K`, is one. `Reconstruction alone`
lists it in the scope, with each arm's own rounds, and it is counted
neither as gained by omitting the kind, nor as on the side of keeping it,
nor as intermittent toward a gain.

Beside them, `Null against sound` gives the goals paired in the two arms
that are reconstructed in every round of one of the two and in none of the
other, each way: the count an edit without meaning makes. `Goals` lists
every goal counted with its round pattern in every arm (`101`: in rounds 1
and 3), as its reading takes them: for a kind, with the tied cells of the
pairs above common, and for `Null against sound`, with those of `sound`
and `null` common. The section `Run` holds the lines that open that of
`summarize-paired.py` (the directory, the list, the cells and provers, the
rounds, the frozen configuration and the libraries), with its caveats: what
a stable difference is, and that with a number of rounds other than three
the stable differences are not those of the decision rule; and whether
every cell that all the arms have was run in one invocation, or how many
were not, as for an arm added to the directory by a later command. It then
gives the arms that hold and lack the guards of each kind, and `Goals not
paired`: the goals of the list with a problem, in some cell, in some arm and
in none in another, with those arms, the kinds whose gains, side of keeping
and intermittent toward a gain leave the goal out (those for which one of
`all` and `keep-K` has a problem of it and the other none), and its rounds
over all cells in every arm. Such a goal is also left out of *follow it*
and of the intermittent toward following of every kind, and of `Null
against sound` when one of those arms has a problem of it and the other
none. The directory is read by `paired_summary.read_run`, as
`summarize-paired.py` reads it, and refused in the same cases; the tool
holds the shared lock of the directory for the whole reading, the problems
and outputs read for the attribution included. It is refused also when it
lacks one of the arms above, and when a problem read for the attribution
cannot be read or a line of it begins as an inversion axiom and is not one
record, with status 2 and one line on standard error.

With `--differing`, the directory needs only the arms `sound` and `core`;
the tool writes to `FILE` the first line of the goal list `LIST`, the
command that prepared it, then every goal of `LIST`, in its order, whose set
of reconstructed rounds differs between the two arms over all cells or with
the outputs of some premise count alone, paired or not: a goal that both
arms reconstruct in every round, but at different premise counts, is
listed. The rounds of a goal over all cells are those of its premise counts
together, so a difference over all cells is one at some premise count too,
and the tool compares each premise count alone. The result is a list that
`run-paired-eval.sh --list` accepts.
Every goal of `LIST` must be a goal of the directory. A list holds at least
one goal, so when no goal differs the tool writes no file and prints one
line saying that no goal of `LIST` differs between `sound` and `core`, with
status 0; if `FILE` exists then, it is refused with status 2 and `FILE` is
left as it is, so that a list of an earlier reading is never taken for the
result.

`tools/compare-inversions.py LEFT RIGHT` compares the inversion axioms of two
problem files, or of the problem files `*.p` at the same relative path under
two directories, by name and up to a renaming of the variables and of the
numbers that the translation mints for its fresh symbols, one to one within
each axiom; an axiom that a problem names twice is compared as the sequence
of its records. It prints each axiom that differs, or that one side lacks,
with both normal forms, and a problem file that one directory lacks, then a
last line `compared P problems, A inversion axioms: D differences`; it exits
with 0 when there is no difference, 1 otherwise and 2 when it cannot read
its arguments, when two directories hold no problem file `*.p` between
them, or when a line begins as an inversion axiom and is not one record of
one line. `tools/inversions.py` defines the forms of the minted numbers and
the normal form. `tests/plugin/test-canon-rules.sh` of the repository,
which `make test` runs here as `test-canon-rules` with neither Rocq nor a
prover, checks `tests/plugin/canon-rules.py`, which reads these modules, on
problems written by hand.

`tools/compare-inversions.py --whole-file LEFT RIGHT` compares two whole
problem files. Every number the translation mints, in a constant, in a
variable (the subject `X<n>` of an inverse, a fresh or refreshed binder
`var_…`) or in a record name (`$_link_<n>`, `$_arrow_<n>`, a name that holds
a minted symbol), is renamed in the order of its first occurrence over a
canonical order of the records, with one renaming for the whole file. A
line is compared as its text and its renamed numbers, so no text stands for
a number. The writer sorts the records by name, so a renaming can move only
the records whose names hold a minted number: those may stand in another
order, while every other line must stand in the same order in both files;
the same lines in another order are a difference. It prints `identical`
(exit 0) for equal bytes, `identical up to numbering` (exit 3) for the same
records up to that renaming and those moves, and otherwise a line naming
the two files and the kind of difference (the line terminators, read from
the bytes and decided first, the order of the records, or a record),
followed for the order or a record by the first line of each side that
differs (exit 1). It exits with 2 when it cannot read its arguments as two
UTF-8 problem files. The docstrings of the tool and of
`tools/inversions.py` define the renaming, the canonical order of the
records and the order the moves keep.

## Extraction configurations

`rebuild-config.sh` is an implementation helper used by the grid commands.
`current` builds exactly the option values committed in
`src/plugin/coq_transl_opts.ml`. Two controlled variants help to understand
the current translator. Each sets one binding of that file and keeps the
committed value of every other. `dependent-types-off` sets
`opt_dependent_types=false`: the translation as it was before dependent types
were handled. `guard-bounds-off` sets `opt_guard_expansion_bounds=false`:
neither the symbol budget nor the clause factor bounds a guard expansion, so
its output lists what the bounds change; it is a build to compare outputs
with, not an evaluation arm. The manifest of a variant records the binding it
sets as one line `NAME=VALUE`, and its `commit=` line pins the values of the
others.

Every build then validates the prefix it installed: the shared
`tests/plugin/singleton_premises.v` probe is translated with the plugin just
installed, and the emitted axioms must agree with the configuration -- the
collapsed singleton-elimination equations when dependent types are handled,
none of them when they are not. The probe tells builds apart by
`opt_dependent_types` only, so it catches a stale artifact of that binding,
which fails the rebuild. The probe does not depend on
`opt_guard_expansion_bounds`.

Configuration builds restore `coq_transl_opts.ml` after installation. They
build in the checkout, so after a variant build the checkout's build products
(`src/plugin/*.cmx*`) are the variant's until the next `make install` rebuilds
them, which it does because the restored file is newer than they are.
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

The screening run evaluates `current` together with `dependent-types-off`. The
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
merely slow cannot pass curation and then fire during a run. Here and in the
consistency checks of the grids, E prover is given each problem with every
axiom a hypothesis (`consistency_problems_for_prover` of
`grid-checkpoint-lib.sh`): its selection of axioms starts from the symbols of
the conjecture and the hypotheses, which `$false` lacks, so that on a large
problem it would keep no axiom and give up at once. The lists of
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

That grammar has three definitions, which mirror each other: the plugin's
reader, `szs_success_of_line` of `src/plugin/atp_names.ml`, which
recognises only the statuses the hook replays (`szs_success_statuses`) and
which `Provers.read_status` applies to the first line naming one of them;
the harness's bash reader, `SZS_STATUS_LINE_RE` and `szs_status` of
`grid-checkpoint-lib.sh`, with `SZS_REPLAY_STATUSES`; and
`tools/szs_status.py`, with `REPLAY_STATUSES`; the last two read the first
status line of an output. `tests/test_replay_candidates.sh` checks the bash
and the Python readers against one table of status lines, and
`tests/unit/test_atp_names.ml` of the repository (`make test-unit`) checks
the plugin's reader on cases of its own; no test runs the plugin's reader
on that table. The line filters of `atp/Makefile`, the `grep` that keeps
the proof and status lines of E's and Vampire's output (the same as the
plugin's prover commands in `src/plugin/provers.ml`), and the regular
expressions of `tools/stat.ml` are separate and older definitions, which
these tests do not cover.

## Other tools

- `diff-transl-configs.sh CONFIG_A CONFIG_B [CONSTANT]` compares translation
  output for two current-tree configurations;
- `atp/run-provers.sh` runs the configured external ATPs directly;
- `tools/stat` computes ATP statistics from the generated output;
- `tools/goal-census.py` aggregates the rows of the hook's mode `census`
  (see "The goal census");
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
  prover and each cell its own `--slice-dir`. The core of the output is read
  by `tools/prover_core.py`, whose header says how and when it is complete.

External ATPs must be installed for screening, confirmation, and library runs.
CVC4 is given its time limit in milliseconds (`--tlimit`), but CVC4 1.8 does
not enforce `--tlimit` reliably, so `htimeout` remains the real limit.
