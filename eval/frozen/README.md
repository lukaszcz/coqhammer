# Frozen goal lists and cells

The goals, the consistency lists (in `consistency/`) and the cells of the
paired evaluation of translation changes. They were fixed before any such
change was measured, and they do not change: a list or a cell edited after a
run would make that run incomparable with the next. A new list or cell is a
new file beside these, never an edit. The last section says how the
historical reference build is made and selected; that build is not kept in
this directory.

## The lists

A goal is identified by the pair (list, goal name). The standard library is
the tuning development, on which the defaults are tuned; stdpp, CoLoR and
Equations are the held-out developments, which confirm them.

The held-out rule: no prover result and no reconstruction result on a
held-out list is produced or read before the tuning decisions are recorded.
The work that runs no prover is allowed on a held-out list: generating its
problems, as in "Generating a list's problems" or with the paired runner's
`--only-generate`, and its goal census (`tools/goal-census.py`). The rule
is a convention: no tool enforces it or warns of it, and the paired runner
runs the provers and the replays on a `heldout-*` list as on any other.

Functor bodies, where guards at abstract module fields occur, hold 277 of
the 320 goals of `tuning-stdlib-sets` (in the body of a functor or of a
module type with parameters) and 6 of `tuning-stdlib-lists` (Mergesort's
`Sort`); held out, they hold 24 goals of `heldout-color-vector`, 20 in
`VecArith.VectorArith (SRT : SemiRingType)` and 4 in
`VecArith.OrdVectorArith (OSRT : OrdSemiRingType)`. stdpp has no module
functors: `heldout-stdpp` abstracts over section variables and type-class
contexts.

| List | Role | Corpus | Names | Propositions | Hooks before reduction |
|---|---|---|---|---|---|
| `tuning-stdlib-lists.txt` | tuning | Stdlib `Lists Vectors Sorting Relations Wellfounded` | 320 drawn | 308 | 940 |
| `tuning-stdlib-sets.txt` | tuning | Stdlib `MSets FSets` | 320 drawn | 307 | 1932 |
| `tuning-dependent-slice.txt` | tuning | the committed fixtures of `corpora/dependent-slice` | all 13 | 13 | 13 |
| `heldout-stdpp.txt` | held-out | stdpp | 320 drawn | 310 | 3683 |
| `heldout-color-vector.txt` | held-out | CoLoR `Util/Vector` | all 317 | 312 | 317 |
| `heldout-equations-examples.txt` | held-out | the examples of the Equations checkout | all 101 | 83 | 101 |
| `heldout-external-equations.txt` | held-out | the installed Equations library | all 186 | 49 | 186 |

Each file begins with two comment lines: the first is the command, run in
`eval/`, that prepares its corpus; the second says how the names were chosen,
either the draw that chose them or `every hook of the prepared corpus`. Then
comes one goal name per line, sorted in byte order (`LC_ALL=C sort`), each
once.

The hook writes a problem only for a goal that is a proposition; on any
other goal, such as an instance of a type class, it does nothing. Such a
goal stays in its list and in every denominator, and a run counts it like
any goal that no prover proves. Most of `heldout-external-equations`, 137
of its 186 goals, are not propositions. The column Propositions was counted
by compiling each reduced corpus, one file at a time, with no
`coqhammer.opt` in the working directory: on a proposition the hook then
warns that it cannot read that file, and on any other goal it says
`Goal not a proposition.`

## Goal names

`prepare-corpus.sh` places a call `hammer_hook "<prefix>" "<name>".` after
the `Proof.` of each proof it can name, where `<prefix>` is the module of
the file and `<name>` the qualified name of the statement, such as
`Stdlib.Lists.List.app_nil_r`; the committed fixtures carry such calls
already. A list holds the `<name>` part: the name the hook carries, which
is not always the name of the constant being proved. `coqnames`, which
places the hooks, names a proof after the last statement it recognises, so
the proof of a statement it does not recognise, such as `Local Lemma` or
`#[global] Instance`, gets the name of a statement before it. In
`heldout-stdpp`, `stdpp.coPset.coPpick` is the hook on the proof of
`Local Lemma coPpick_raw_elem_of`, which follows
`Definition coPpick`. A goal is still identified by its hook's name.

The same rule gives a name twice: the stdlib corpus of
`tuning-stdlib-lists` has two hooks named
`Stdlib.Sorting.Permutation.Permutation_map`, the second on the proof of the
instance `Permutation_map'`, and stdpp has three named
`stdpp.pmap.Pmap_fold`, on three local lemmas. The hook writes its problem
and its outputs under its name, so two hooks with one name would overwrite
each other's files. The goal of a name is therefore its first hook, in the
byte order of the file paths and then in the order of the file; a later
hook with the same name is never a goal.

## Preparing a list

From `eval/`, with the helper binaries of `tools/` built (`make -C tools`):

```bash
./prepare-corpus.sh stdpp                # the first line of the list
tools/keep-hooks.py frozen/heldout-stdpp.txt
```

`prepare-corpus.sh` replaces `problems/` with the hooked corpus.
`tools/keep-hooks.py LIST` then deletes from `problems/**/*.v` every hook
that is not the goal of a listed name, the text
` hammer_hook "<prefix>" "<name>".` and nothing else, which leaves the line
as it was before the hook was placed. It prints
`kept K of H hooks, deleted D`; K is the number of names of the list. A
listed name with no hook makes it fail, which shows that the corpus was not
prepared from the libraries the list was made from; `tools/keep-hooks.py
--help` gives every case in which it fails and its exit status.

## Generating a list's problems

From `eval/`, after preparing the list as above, the hook of every listed
goal writes its problems at the frozen cells:

```bash
. frozen/cells.env                       # sets CELLS
echo gen-atp > coqhammer.opt
rm -rf logs/atp atp/problems
COQHAMMER_HOOK_CELLS="$CELLS" make -k -j 12 atp COMPILE_TIMEOUT=5400
rm coqhammer.opt
```

`coqhammer.opt` puts the hook in its `gen-atp` mode, and
`COQHAMMER_HOOK_CELLS` limits it to the cells of `cells.env`. For each goal
that is a proposition and each cell, it writes `atp/problems/<cell>/<name>.p`
with its companions `<name>.prov`, the provenance sidecar, and `<name>.meta`.
A goal without a problem leaves a notice in its log in `logs/atp/`. In these
lists every such goal is one that is not a proposition, whose notice is
`Goal not a proposition.`; a goal with existential variables, of which they
have none, writes no problem either, with the notice
`CoqHammer bug: please report: "Anomaly: grounding a non evar-free term"`.

Two generations of a list at one commit, with the library versions below,
give the same problems and companions byte for byte, whatever the `-j`. A
goal's problem at a cell and its companions depend on that goal and cell
alone, not on the other cells of `COQHAMMER_HOOK_CELLS` or their order, nor
on the other goals of the list: a generation of some of the cells, in any
order, or of a list of some of the goals, writes for each of its goals and
cells the bytes a generation of the whole list at the `CELLS` of
`cells.env` writes. Under the baseline translation defined below, its
`knn-128` problems, rewritten as below, match the `input_sha256` of the rows
files below.

No record of the hashes of a list's problems is kept in this directory or
elsewhere in the repository; one is made when needed. From `eval/`, with
`ARMS.tsv` holding one arm `ARM`,

```bash
./run-paired-eval.sh --list frozen/<list>.txt --arms ARMS.tsv --out DIR --only-generate
```

generates the list's problems at the frozen cells and writes
`DIR/ARM/problems.tsv`: a row per problem with its goal, its cell, the
sha256 of the problem, of its `.prov` and of its `.meta`, and statistics
read from the problem's bytes (`../README.md`, "The paired runner"). The
arm of an empty preamble, the line `base` followed by three TABs, gives the
default translation. The arm `baseline` gives the baseline translation (see
"The consistency lists"): its line is the name, a TAB, the preamble

```text
Unset Hammer InversionGuardOmission. Unset Hammer MembershipBridge. Unset Hammer AppliedTyping. Unset Hammer MutualFixpoints. Unset Hammer IndexTerms. Unset Hammer InversionSimplification. Unset Hammer LocalFacts.
```

and two TABs. A later generation, made the same way with the same arm into
another directory `LATER`, is checked against that record by

```bash
grep -vxFf DIR/ARM/problems.tsv LATER/ARM/problems.tsv
```

which prints the rows of the later table that are not rows of the recorded
one, and nothing when every problem it wrote has the recorded bytes and
companions; with the same cells and goals the two tables are identical.

## The draws

`tools/keep-hooks.py --sample N --cap C --seed S`, run on a prepared corpus,
changes nothing and prints the names of N goals, sorted. It lists the hooks
of `problems/**/*.v` in the byte order of the file paths and, within a
file, in their order there; shuffles that list with Python's
`random.Random(S).shuffle`; and walks it, taking a hook unless its file has C
goals already or its name was taken already, until it has N names; when
the hooks run out first, it fails. The draw depends only on the paths and
the contents of the files, not on the locale or on `PYTHONHASHSEED`.

The draw shuffles hooks, not goals: a name with k hooks has k chances to be
drawn, and the cap is charged to the file of the hook the walk reaches. It
stays so because the lists below were drawn so: a change to the shuffled
population or to the walk changes every draw, and the second line of a list
would no longer reproduce it. In the corpora of these lists every name with
several hooks has them all in one file, so the cap is charged to the file
of its goal.

| List | N | C | S |
|---|---|---|---|
| `tuning-stdlib-lists.txt` | 320 | 45 | 20261122 |
| `tuning-stdlib-sets.txt` | 320 | 45 | 20261122 |
| `heldout-stdpp.txt` | 320 | 20 | 20261123 |

On the corpora of the versions below, each draw gives its list exactly.

## Library versions

The lists were made from, and prepare with, Rocq 9.2.0 and its standard
library `rocq-stdlib` 9.2.0; `rocq-stdpp` 1.13.0; `rocq-color` 1.8.6, with
`rocq-bignums` 9.0.0+rocq9.2; and `rocq-equations` `dev`, pinned to the
checkout `eval/_external/Coq-Equations` at commit
`c4e99d8953cee0396a391fe017204bbc2af1fb88`, whose examples are built in
`_build/default/examples`. Rocq and its standard library come with the
switch. `install-external-libs.sh` installs `rocq-stdpp` and `rocq-color`,
which brings `rocq-bignums` with it, clones the Equations checkout at that
commit, pins `rocq-equations` to it and installs it, and builds the
checkout's examples.

## The cells

`cells.env`, sourced by the runner, fixes the cells and the budgets:

* `CELLS`: the premise cells `knn-32 knn-128 knn-1024`, in the form
  `COQHAMMER_HOOK_CELLS` takes, so the runner passes the value to the hook
  as it is.
* `PROVERS`: `eprover vampire z3 cvc4`. A cell of the primary endpoint is a
  pair of `CELLS` and `PROVERS`; these are the allowed cells of every arm of
  the final evaluation, and of the decision by kind of guard.
* `PROVERS_LIGHT`: `eprover vampire`, for the smoke run and the first
  measurement by kind of guard, which decide nothing, and for nothing else.
* `ATP_TIME`: 10, the limit in seconds per prover and problem, which the
  runner passes to `atp/Makefile` as `TIM`.
* `ROUNDS`: 3 paired rounds, with the order of the arms rotating.

Reconstruction runs at the plugin's defaults; the last comment of
`cells.env` says which limits those are.

## The consistency lists

`consistency/<list>.txt` is the consistency list of the frozen list
`<list>.txt`: the goals whose problem, with its conjecture replaced by
`$false`, the consistency runs on that list expect no prover to refute.
Below, the baseline is the translation whose problems the rows of the
curated lists were made from: the translation with `Hammer
InversionGuardOmission`, `Hammer MembershipBridge`, `Hammer AppliedTyping`,
`Hammer MutualFixpoints`, `Hammer IndexTerms`, `Hammer
InversionSimplification` and `Hammer LocalFacts` unset, which the arm
`baseline` above generates. The arm of an empty preamble generates the
default translation, in which every one of the seven but `Hammer
MembershipBridge` is set.

| List | Source | Entries |
|---|---|---|
| `tuning-stdlib-lists.txt` | curated, below | 308 |
| `tuning-stdlib-sets.txt` | curated, below | 307 |
| `tuning-dependent-slice.txt` | `corpora/dependent-slice/consistency-lemmas.txt` | 13 |
| `heldout-stdpp.txt` | `corpora/stdpp/consistency-lemmas.txt` | 89 |
| `heldout-color-vector.txt` | `corpora/color-vector/consistency-lemmas.txt` | 312 |
| `heldout-equations-examples.txt` | `corpora/equations-examples/consistency-lemmas.txt` | 71 |
| `heldout-external-equations.txt` | `corpora/external-equations/consistency-lemmas.txt` | 49 |

Every list is laid out as the frozen lists are: its first line is the first
line of its frozen list, the command that prepares the corpus; every other
comment line begins with `#` and says where the entries come from; then
comes one name per line, each once. The curated lists are in byte order, as
the frozen lists are; a list with a corpus source keeps the order of its
source, which need not be byte order (`heldout-external-equations.txt` is
not sorted). `tools/keep-hooks.py frozen/consistency/<list>.txt`, run after
that command, keeps the hooks of a list's entries, so their problems are
generated as above. Like the frozen lists, the consistency lists and their
rows do not change.

### The lists with a corpus source

The five lists with a corpus source hold the entries of that corpus's
`consistency-lemmas.txt` unchanged and in its order, without its comments.
They are drawn from the whole corpus, not from the goals of the frozen list,
but only for stdpp does that leave entries outside it: 76 of the 89 entries
of `consistency/heldout-stdpp.txt` are not goals of `heldout-stdpp.txt`,
while every entry of the other four is a goal of its frozen list
(`heldout-color-vector` 312 of 312, `heldout-equations-examples` 71 of 71,
`heldout-external-equations` 49 of 49, `tuning-dependent-slice` 13 of 13).
Generating a frozen list's problems therefore gives the problems of every
entry of its consistency list, except for stdpp, whose consistency list is
generated on its own. Every entry has a hook in the corpus its list's first
line prepares, so none was dropped. The entry `stdpp.pmap.Pmap_fold` has
three hooks; as for a goal of a frozen list, its goal is the first one (see
"Goal names").

The entries were chosen when each source was made, with the translation of
that time, as the header of the source says; that choice is not
re-established at the baseline, and these lists have no rows. On the
problems of `tuning-dependent-slice` generated as above at the baseline,
its 13 entries, checked with `--against` as below at the script's default
of 10 s at `knn-32` and at `knn-128`, all come out `NORESULT`: E prover
gives up and Vampire times out on each, so `KEEP` is not reached within
that limit, and no prover refutes any.

### The curated lists

The two stdlib tuning lists were curated from the problems of their frozen
list at the cell `knn-128`, generated as above with the arm `baseline`, by
running in `eval/`

```bash
tools/curate-consistency-lemmas.sh --refuters "z3 cvc4" atp/problems/knn-128 OUT 30
```

The script replaces each conjecture by `$false` and runs E prover and
Vampire on the rewritten problems, and with `--refuters` Z3 and CVC4 as
well, with the command lines of `atp/Makefile`, here at 30 s per prover.
E prover is given each problem with every axiom a hypothesis
(`consistency_problems_for_prover` of `grid-checkpoint-lib.sh`). Its
selection of axioms starts from the symbols of the conjecture and the
hypotheses, and `$false` has none: on a problem of thousands of axioms, as
at `knn-1024`, it keeps none of them as axioms and gives up within a
fraction of a second. On the problems of `knn-128`, at which the rows were
made, E searches to its limit in either form (8 entries of
`tuning-stdlib-lists` at 10 s).
Z3 and CVC4 take part because the consistency runs on these lists use all
four provers: a goal that one of them refutes at the baseline cannot serve
as a canary. The limit is three times the 10 s of `ATP_TIME`, at which the
consistency runs check, so that a goal whose refutation is merely slower
than the check is found here and kept off the list rather than firing as an
alarm later.

`consistency/<list>.rows.tsv` is the script's `OUT.rows.tsv`: a header and
a row per candidate, with the lemma, the sha256 of its rewritten problem,
the raw verdict of each of the four provers (`none` for an empty output,
from a prover killed by the backstop of `atp/Makefile`) and the outcome:
`VACUOUS` when a prover refuted the problem, `KEEP` when E prover and
Vampire both reported its axioms satisfiable, `NORESULT` otherwise. The
rows hold no path.

An entry of a curated list is a candidate that no prover refuted at the
baseline: a row whose outcome is `KEEP` or `NORESULT`. The entries follow
from the rows, in the order of the rows file, which is byte order, by
running in `eval/frozen/`

```bash
awk -F'\t' 'NR > 1 && ($NF == "KEEP" || $NF == "NORESULT") { print $1 }' consistency/<list>.rows.tsv
```

They are not the script's `OUT`, which holds the `KEEP` names only. An entry
is unrefuted by E prover, Vampire, Z3 and CVC4 at 30 s; it is not shown
satisfiable. No row of either list is `KEEP`, and none is `VACUOUS`: all
308 rows of `tuning-stdlib-lists` and all 307 of `tuning-stdlib-sets` are
`NORESULT`, so each list holds every goal of its frozen list that has a
problem. On every candidate E prover gave up and Vampire timed out, and Z3
and CVC4 gave up or left no output. `KEEP` needs E prover and Vampire to
report the axioms satisfiable, and all 308 rewritten problems of
`tuning-stdlib-lists` and 306 of the 307 of `tuning-stdlib-sets` contain
both a constructor discrimination axiom (`$_discrim_`) and an injectivity
axiom (`$_inj_`), 307 and 275 of them both for one infinite type, `nat`,
`list` or `positive`, such as `O` distinct from every `S x` with `S`
injective. Such axioms have only infinite models, so finite model building
cannot find one, and a satisfiable verdict needs a saturation, which neither
prover reached within 30 s. The lists therefore check that a translation
keeps these problems unrefuted, not that they are consistent: a refutation
of an entry detects a regression, and a timeout proves no consistency.

### Reading a run against the lists

On a variant's problems of a list's entries, generated as above for a cell
into `PROBLEM_DIR` (`atp/problems/<cell>`), running in `eval/`

```bash
tools/curate-consistency-lemmas.sh --against frozen/consistency/<list>.txt \
  --refuters "z3 cvc4" PROBLEM_DIR OUT 10
```

reports each entry with every prover's verdict in `OUT.rows.tsv`; an entry
with no problem is `MISSING`, and an entry that a prover refutes is
`VACUOUS`. What a refutation is read against depends on the list:

* The two curated lists have rows at the baseline,
  `consistency/<list>.rows.tsv`, at 30 s, in which no prover refuted any
  entry. A refutation of one of their entries by any of the four provers is
  a change from its row, and an alarm.
* The lists with a corpus source have no rows at the baseline. A refutation
  of one of their entries under a variant is read against the same entry
  under the control arm of the same run, at the same commit and cells with
  the variant's switch off: it is an alarm when the control does not refute
  it.

An entry that no prover refutes is not shown consistent: a timeout proves
no consistency.

## The historical reference

The historical reference is CoqHammer at commit
`ba29cd02abd5395cb223b2c474f581ecd90f5af1`, built in an install prefix of
its own. It is a separate reference arm, run on the frozen lists beside
the arms of the current revision, which all run on one installed plugin. It
enters no decision: every comparison that decides a default is between arms
of the current revision.

Relative to `eval/`, its checkout is `_worktrees/ref-ba29cd0`, a detached
git worktree at that commit, and its prefix is `_installs/ref-ba29cd0`.
`eval/.gitignore` ignores both `/_worktrees/` and `/_installs/`, so neither
is part of a clone: a fresh clone builds them again. From the root of the
repository, with the workspace's opam switch active (Rocq 9.2.0 and the
libraries of "Library versions"):

```bash
root=$(git rev-parse --show-toplevel)
git worktree add --detach eval/_worktrees/ref-ba29cd0 ba29cd02abd5395cb223b2c474f581ecd90f5af1
(cd eval/_worktrees/ref-ba29cd0 &&
  eval/rebuild-config.sh current --label ref-ba29cd0 \
    --prefix "$root/eval/_installs/ref-ba29cd0")
```

The last command runs that commit's own `rebuild-config.sh`, which builds
the checkout it lives in with the switch's Rocq and installs into the prefix
only: the `.vo` files of `Hammer` under `coq/user-contrib/Hammer`, the
findlib packages `coq-hammer` and `coq-hammer-tactics` (the plugin is built
against the tactics package it has just installed there), and `predict` and
`htimeout` under `bin/`. The installed CoqHammer of the switch is left as
it is. The prefix borrows the rest by symbolic links into the switch:
`coq/theories`, every library of the switch's `user-contrib` other than
`Hammer` (`Stdlib`, `Ltac2`, `stdpp`, `CoLoR`, `Bignums`, `Equations`), and
the files of `rocq-runtime`. The prefix holds about 3.4 MB.

The marker `_installs/ref-ba29cd0/.coqhammer-eval-prefix` holds the line
`coqhammer-eval-prefix-v1` and the line `prefix=` followed by the absolute
path of the prefix; `rebuild-config.sh` erases and rebuilds only a prefix
whose marker names that very path. A rebuild in place is therefore the
`rebuild-config.sh` command alone, since `git worktree add` fails once the
worktree exists. Beside the marker, `manifest.env` records the label,
`kind=current`, `config=current`, `commit=` with the full hash above, the
prefix and `built_at`.

A compilation selects the reference with `-coqlib`, which the runners pass
as `COQFLAGS="-coqlib <prefix>/coq"`, together with the prefix's `bin/` in
front of `PATH`, as `evaluate.sh` does for its prefix:

```bash
prefix=$root/eval/_installs/ref-ba29cd0
PATH="$prefix/bin:$PATH" rocq c -coqlib "$prefix/coq" FILE.v
```

* `-coqlib` alone selects both the `.vo` files and the plugin: Rocq loads
  `Hammer` from `<prefix>/coq/user-contrib/Hammer` and the plugin's
  `.cmxs` files from the findlib packages of the prefix, which it finds
  beside `<prefix>/rocq-runtime`. No `OCAMLPATH` is needed for that. The
  `.vo` files of the standard library and of the external libraries the
  corpora need resolve through the links: `From stdpp Require Import
  base.`, `From CoLoR Require Import VecUtil.` and `From Equations Require
  Import Equations.` compile under `-coqlib <prefix>/coq`. The OCaml plugin
  of such a library, Equations' for one, is not linked into the prefix;
  Rocq loads it from the switch's findlib path.
* The plugin runs `predict` and `htimeout` by name, so `PATH`, not
  `-coqlib`, selects the prefix's copies.
* Its hook knows the same four modes of `coqhammer.opt` (`check`,
  `gen-atp`, `reconstr`, `prove`) and is imported as
  `From Hammer Require Import HammerHook.`, as the prepared corpora do. It
  does not read `COQHAMMER_HOOK_CELLS`: `gen-atp` writes every one of its
  ten cells, `knn` and `nbayes` at 32, 64, 128, 256 and 1024 premises,
  whatever the variable says, the frozen cells among them. It writes
  `atp/problems/<cell>/<name>.p` and `<name>.meta` under the working
  directory of the compilation, the layout of the current hook, and no
  provenance sidecar `<name>.prov`; so the arm runs from this checkout's
  `eval/` with only the library path and `PATH` switched.
* Its `reconstr` differs from the current hook's, as its source reads
  (`hammer_hook_tac` in `src/plugin/hammer_main.ml` of that commit). It
  walks the ten cells and the four provers `vampire`, `eprover`, `z3` and
  `cvc4`, reading `atp/o/<prover>-<cell>/<name>.p`, but it replays an output
  only when it contains `SZS status Theorem`; the current hook also replays
  one that reports `ContradictoryAxioms`. For a `Theorem` output with no
  result yet it writes `out/<prover>-<cell>/<name>.out`, holding
  `Success <name> <prover>-<cell> <tactic>` when a tactic reconstructs the
  goal and `Failure <name> <prover>-<cell>` when none does. For an output
  with any other status, `ContradictoryAxioms` included, it writes no
  `.out` at all.

The links make the prefix depend on the switch: the `Hammer` files of the
prefix are compiled against the switch's libraries, so after a change of
those libraries the reference is rebuilt. Reinstalling this checkout's own
CoqHammer into the switch (`make install`, `just check`) needs no rebuild:
`Hammer` and its findlib packages are installed in the prefix, not linked.
