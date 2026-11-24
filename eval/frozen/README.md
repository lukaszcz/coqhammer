# Frozen goal lists and cells

The goals and the cells of the paired evaluation of translation changes. They
were fixed before any such change was measured, and they do not change: a
list or a cell edited after a run would make that run incomparable with the
next. A new list or cell is a new file beside these, never an edit.

## The lists

A goal is identified by the pair (list, goal name). The standard library is
the tuning development, on which the defaults are tuned; stdpp, CoLoR and
Equations are the held-out developments, which confirm them. Functor
bodies, where guards at abstract module fields occur, hold 277 of the 320
goals of `tuning-stdlib-sets` (in the body of a functor or of a module type
with parameters) and 6 of `tuning-stdlib-lists` (Mergesort's `Sort`); held
out, they hold 24 goals of `heldout-color-vector`, 20 in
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
