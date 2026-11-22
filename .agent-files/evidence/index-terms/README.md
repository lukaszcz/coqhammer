# Constructor result indices: the defect, and a prototype of the reader

Two results, both on the workspace switch (Rocq 9.2; `src` identical to `ba29cd0`):

1. **Defect.** A computed constructor result index is emitted over an anonymous fixpoint lift, so a family's introduction and elimination rules share no function symbol.
2. **Prototype.** The reader of PLAN.md §3.1 (expose heads, refold named fixpoints, fall back to the written term) behaves as specified on twelve fixtures, passes the existing test suites, and changes no axiom in the existing translation tests.

No prover comparison was run: this is shape evidence, not a solve rate. The design note's probe (§10.4) measured 0 of 4 prover cells on such an inverse as emitted and 2 of 4 once the equation named the source function.

## 1. The defect at the baseline

```sh
rocq c IndexTerms.v > dump.log
```

`IndexTerms.v` declares four families and prints their declaration and constructor bundles with `Hammer_transl`. `dump.log` is the unedited output.

| Declaration | Constructor axiom (introduction) | Index equation in `$_inversion_` (elimination) |
|---|---|---|
| `mk2 : app2 (n + m)` | lifted typing `$_type_94`, unfolding to `app2(add(n,m))` | `i = $_fix_35(i, n, m)` |
| `mk3 : app3 (S n + m)` | lifted typing `$_type_156`, unfolding to `app3(add(S(n),m))` | `i = S($_fix_35(i, n, m))` |
| `join : vec A (n + m) -> joined A (m + n)` | lifted typing `$_type_452`, field and result over `add` | field guard `HasType(x, vec(A, add(n,m)))`, but `i = $_fix_223(A, i, n, m, m, n)` |
| `st : stepv (n * m) (S n + m)` | `stepv(mul(n,m), add(S(n),m))` | `i = $_fix_600(i, j, n, m)` and `j = S($_fix_516(i, j, n, m))` |

* **Introduction and elimination share no function symbol.** `st`'s own axiom names `mul` and `add`; the inverse of the same predicate names two fresh symbols. Each fresh symbol gets its own copy of the fixpoint's equations (`$_fix_35…$O`, `…$S`), and nothing short of induction relates it to the named function that hypotheses and lemmas mention.
* **The fresh symbols take dead context arguments.** `$_fix_35` is applied to the index variable `i`, which its defining equations never read (`$_fix_35(v0, O, v3) = v3`). `$_fix_223` takes `A`, `i` and a first copy of `n, m` the same way. Two lifts of one source function in different contexts are therefore different terms.
* **Normalization does expose constructor heads.** `S n + m` becomes `S(…)`, which matching wants; only the stuck remainder loses its name.
* **Field types are unaffected.** `Coq_typing.destruct_type_eval` reifies binder types unevaluated and evaluates only the result application, so the defect is confined to result indices.

Cause, read from the source: `Coq_typing.destruct_type_app` evaluates the constructor's result type to normal form. `eval` unfolds a named fixpoint to its `Fix` value, and a stuck application reifies as that anonymous `Fix` applied to its arguments (`coq_typing.ml`, `apply_args`), which `convert` then lifts under a fresh name. `Coqterms.whnf_head` behaves the same way after one unfolding step (`fix_iota` substitutes the block for the recursive name). The readers are `mk_inversion`, `mk_prop_inversion` and `Coq_erasure.constructor_index_data`.

## 2. Prototype of the reader

`reader-prototype.patch` (188 added lines over five files in `src/plugin`) implements PLAN.md §3.1: refolding in `Coqterms.whnf_head`, `expose_index`, the syntactic telescope split and the two fallbacks in `coq_erasure.ml`, and the reader's use by `constructor_index_data`, both inversions and the constructor's own axiom. It is a test vehicle, not the implementation: the switch is the environment variable `HAMMER_INDEX_TERMS` (`0` restores the legacy path), not a `Hammer` option. The patch is not applied in the repository.

```sh
git apply .agent-files/evidence/index-terms/reader-prototype.patch && make install
cd .agent-files/evidence/index-terms
rocq c Reader.v > reader-on.log
HAMMER_INDEX_TERMS=0 rocq c Reader.v > reader-off.log
python3 extract.py reader-on.log > reader-on.txt; python3 extract.py reader-off.log > reader-off.txt
cd ../../.. && make quicktest && make test-extraction      # reader on
git checkout -- src && make install                         # restore the baseline
```

### Fixtures (`Reader.v`; full tables in `reader-on.txt`, `reader-off.txt`)

| Fixture | Written index | Legacy inverse | Reader: inverse and constructor axiom | Exercises |
|---|---|---|---|---|
| `app2` | `n + m` | `$_fix(i,n,m)` | `add(n,m)` | stuck fixpoint kept by name |
| `app3` | `S n + m` | `S($_fix(i,n,m))` | `S(add(n,m))` | one unfolding step, recursive call refolded |
| `fam_2` | `2 + n` | `S(S(n))` | `S(S(n))` | two steps down to a bare field |
| `fam_s` | `S (n * m)` | `S($_fix(i,n,m))` | `S(mul(n,m))` | literal head over a stuck argument |
| `joined` | `m + n` | `$_fix(A,i,n,m,m,n)` | `add(m,n)` | data family with a parameter |
| `stepv` | `n * m`, `S n + m` | `$_fix(…)`, `S($_fix(…))` | `mul(n,m)`, `S(add(n,m))` | predicate; constructor statement agrees |
| `fam_id` | `id n` | `n` | `n` | reduces to a bare field; still forded |
| `fam_d` | `double n` | `$_fix(i,n,n)` | `double(n)` | stuck non-recursive definition kept by name |
| `fam_l` | `length (x :: l)` | `S($_fix(i,l))` | `S(length(nat,l))` | `fun A => fix` shape, refolded with its parameter |
| `fam_m` | `f1 (S n)`, mutual | `S($_fix(i,n))` | `f1(S(n))` | fallback: other component of a mutual block |
| `fam_h` | `hid n` | `S($_fix(i,n))` | `hid(n)` | fallback: fixpoint hidden inside a definition |
| `fam_p` | `Nat.pow 2 9` | `S^512(O)` | `pow(2,9)` | fallback: exposure limit of 256 nodes |

In every row the reader's inverse and the constructor's own axiom state the same index term. On the legacy path they do in none: the constructor axiom keeps the written term (`add(S(S(O)),n)` for `fam_2`, `id(nat,n)` for `fam_id`) while the inverse has the normal form. With the reader on, `reader-on.log` contains no `$_fix_` symbol (31 lines mention one with it off).

Two further observations:

* **Legacy normalization is unbounded.** For `fam_p` it writes the 512-successor numeral twice into one 30 KB inverse and once into a 15 KB constructor axiom; the whole log is 70 KB against 20 KB with the reader. A larger closed exponent grows this without limit.
* **An enum's constructor axiom changes too.** `fam_id` classifies as an enum in both modes. Its constructor axiom is `mkid(n) = mkid(id(nat,n))` on the legacy path, because the tag takes the written occurrence index, and the trivial `mkid(n) = mkid(n)` with the reader.

### What the prototype corrected in the specification

* **Only a stuck elimination is returned folded.** The first version folded every head reached from a constant, so `id n` came back as `id(nat,n)` instead of the bare field. A `Fix` or `Case` that cannot fire, or an under-applied abstraction, is returned folded; a variable, constructor or sort is returned as it is.
* **Refresh the binders once.** Refreshing each peeled binder after a capture-avoiding substitution produced names of a new shape (`var_var_1_a_…`), which broke one existing shape assertion that pins `var_[0-9]+_a_[0-9]+`. One `refresh_bvars` on the declared type before peeling gives the legacy shape, and the assertion passes.

### Existing tests with the reader on

* `make quicktest` and `make test-extraction` pass, the latter including the ATP consistency canaries.
* `existing-tests.tsv`: twelve prover-free or shape-test files compiled in both modes, fresh identifiers normalized. All 631 axiom lines are identical. Eight other lines differ, all prover and reconstruction messages that vary between runs.

So no existing fixture has a family whose result indices the reader changes, and the reader perturbs nothing else in them.

## Limits

* Hand-written fixtures at one revision; no prover run and no corpus count of families with computed result indices.
* The prototype exposes every result position, not only the informative ones; it accepts any constant-headed result instead of checking for the constructor's own inductive; and it has no `Hammer` option, so on/off/on within one process is untested.
* Classification changes were checked only on the existing fixtures, where there are none. A family whose pattern is bare only beyond the reduction budget could still change class.
* Translation time was not measured.
* The dead-argument behaviour of anonymous lifts is recorded as observed, not analysed.
