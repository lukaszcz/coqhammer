# Mutual fixpoint blocks: the defect, and a prototype of sibling naming

Two results, both on the workspace switch (Rocq 9.2; `src` identical to `ba29cd0`):

1. **Defect.** A component of a mutual fixpoint block is translated into equations over its own name, but every other component of the block gets a fresh symbol, separately in each component's bundle. No formula relates a component to the sibling it calls.
2. **Prototype.** Naming each sibling by its own constant (PLAN.md §3.5) behaves as specified on the fixtures, passes the existing suites once four assertions that pin the old shape are updated, and changes nothing else in the existing translation tests.

No prover comparison was run: this is shape evidence, not a solve rate.

## 1. The defect at the baseline

A non-mutual named fixpoint is fine: `Nat.add` gives `add(O,m) = m` and `add(S(n),m) = S(add(n,m))`. For `Fixpoint even … with odd …` (`mutual-off.log`):

| Bundle | Equations |
|---|---|
| `even` | `even(O) = true`, `even(S(x)) = $_fix_1_1_odd(x)`, `$_fix_1_1_odd(O) = false`, `$_fix_1_1_odd(S(x)) = even(x)` |
| `odd` | `odd(O) = false`, `odd(S(x)) = $_fix_19_0_even(x)`, `$_fix_19_0_even(O) = true`, `$_fix_19_0_even(S(x)) = odd(x)` |

* **`even(S(x)) = odd(x)` is not derivable** from the two bundles together. `$_fix_1_1_odd` and `odd` satisfy the same equations, but identifying them needs induction.
* **The equations are repeated per bundle.** With all components of an `n`-component block selected, the problem holds `n` copies of every component's equations over `n(n-1)` fresh symbols: 18 equations and 6 fresh symbols for the three-component `r0`/`r1`/`r2`, against 6 and 0 once siblings are named.
* **The index-term reader cannot refold a sibling.** It has no name to put back, so it falls back to the written term (`evidence/index-terms`, fixture `fam_m`).

Cause, read from the source: `fix_lifting` (`coq_transl.ml`) gives the selected component the definition's name and every other component `$_fix_<id>_<binder>`, then lifts all bodies into the current bundle.

## 2. Prototype

`mutual-prototype.patch` (definition side only; applies to `ba29cd0`) and `reader-with-siblings.patch` (the same plus the reader prototype of `evidence/index-terms` and sibling refolding in it; also applies to `ba29cd0`). Both are test vehicles: the switches are the environment variables `HAMMER_MUTUAL_FIXPOINTS` and `HAMMER_INDEX_TERMS` (`0` restores the legacy path), not `Hammer` options. Neither patch is applied in the repository.

```sh
git apply .agent-files/evidence/mutual-fixpoints/reader-with-siblings.patch && make install
cd .agent-files/evidence/mutual-fixpoints
rocq c Mutual.v > mutual-on.log;                                 mv closure-*.p on/
HAMMER_MUTUAL_FIXPOINTS=0 rocq c Mutual.v > mutual-reader-only.log; rm closure-*.p
HAMMER_MUTUAL_FIXPOINTS=0 HAMMER_INDEX_TERMS=0 rocq c Mutual.v > mutual-off.log; mv closure-*.p off/
cd ../../.. && make quicktest && make test-extraction             # both on
git checkout -- src tests/plugin/check-extraction-transl.sh && make install   # restore the baseline
```

`mutual-off.log` and `off/` were checked against a build of the restored baseline: identical once fresh identifiers are normalized.

How a sibling is found: the candidate is the constant in the owner's module named after the component's binder. It is accepted only if its stored value is the owner's value with the selected component replaced (binders are named by de Bruijn level, so equal blocks are syntactically equal). The owner's bundle then names the sibling and does not lift its body, and `get_axioms` delivers the bundles of all siblings of every selected definition, together with their case dependencies.

### Definitions (`Mutual.v`, `mutual-on.log`)

| Fixture | Shape | Equation naming the sibling | Fresh symbols |
|---|---|---|---|
| `even`, `odd` | two components over `nat` | `even(S(x)) = odd(x)`, `odd(S(x)) = even(x)` | none |
| `r0`, `r1`, `r2` | three components, each calling the next | `r0(S(x)) = r1(x)`, `r1(S(x)) = r2(x)`, `r2(S(x)) = r0(x)` | none |
| `tsize`, `fsize` | components over the mutual inductives `tree`, `forest` | `tsize(node(x,f)) = S(fsize(f))`, `fsize(fcons(t,f)) = add(tsize(t), fsize(f))` | none |
| `pe`, `po` | block under a section variable (`fun c => fix …`) | `pe(c,S(x)) = po(c,x)` | none |
| `M.me`, `M.mo` | block inside a module | `M.me(S(x)) = M.mo(x)` | none |
| `le`, `lo` | parameters bound inside the block | `le(A,cons(A,x,l)) = lo(A,l)` | none |
| `man` | block written inside one `Definition`; no sibling constant | `man(S(x)) = $_fix_…_b(x)` | kept |
| `col` | as `man`, with a binder named like the unrelated constant `odd` | `col(S(x)) = $_fix_…_odd(x)` | kept: the candidate is rejected |
| `Nat.add` | not mutual | unchanged | — |

### Delivery when one component alone is selected (`on/`, `off/`)

`Hammer_dump_transl` writes the whole axiom closure of one definition.

| Selected | Legacy | Prototype | Bytes (legacy → prototype) |
|---|---|---|---|
| `even` | `even`'s two equations, two over the fresh sibling, `nat`'s theory | `$_def_even$*`, `$_def_odd$*`, `$_typeof_odd`, `nat`'s theory | 3499 → 3861 |
| `r0` | `r0`'s equations and four over two fresh symbols | `$_def_r0$*`, `$_def_r1$*`, `$_def_r2$*` and both siblings' typing | 3684 → 3842 |
| `tsize` | `tsize`'s equation, two over the fresh sibling, theory of `tree` and `forest` | `$_def_tsize$*`, `$_def_fsize$*`, `$_typeof_fsize`, theory of `tree` and `forest` | 4818 → 5137 |

* The equations delivered are the same in number; the growth is one typing axiom (with its arity definition) per sibling.
* `r2` is delivered with `r0` although `r0` calls only `r1`: every sibling of the block is delivered, so no transitive closure is needed.
* `forest`'s theory still arrives with `tsize`. In the prototype it comes from `fsize`'s own case dependency, which is why the siblings' case dependencies are delivered too.
* A first version recorded siblings in the case-dependency table and closed `get_axioms` transitively. It gave the same output here, but a transitive closure can change problems that have no mutual block. The final version computes the siblings from the declarations and adds exactly one level.

### The reader on a mutual component (`reader-with-siblings.patch`)

| Fixture | Written index | Legacy | Reader alone | Reader with siblings |
|---|---|---|---|---|
| `fam_t` | `tsize (node k f)` | `S($_fix(i,f))` | `tsize(node(k,f))` (fallback) | `S(fsize(f))` |
| `fam_c` | `c0 (S (S n))` | `S(S($_fix(i,n)))` | `c0(S(S(n)))` (fallback) | `S(S(c2(n)))` |
| `fam_q` | `qe c (S (S n))` | `S(S($_fix(i,c,n)))` | `qe(c,S(S(n)))` (fallback) | `S(S(qe(c,n)))` |
| `fam_e` | `even (S n)` | `$_fix(i,n)` | `even(S(n))` | `even(S(n))` |
| `fam_r` | `r0 (S (S n))` | `$_fix(i,n)` | `r0(S(S(n)))` | `r0(S(S(n)))` |
| `fam_pe` | `pe c (S n)` | `$_fix(i,c,n)` | `pe(c,S(n))` | `pe(c,S(n))` |
| `fam_man` | `man (S n)` | `$_fix(i,n)` | `man(S(n))` | `man(S(n))` |

* The first three rows are the reader's mutual fallback removed: reduction passes through one sibling (`fam_t`), two different siblings (`fam_c`), and a sibling and back with a section parameter (`fam_q`). The constructor's lifted typing axiom states the same term.
* The next three rows reduce to a sibling call with no constructor above it. The reader exposes constructor heads only, so it keeps the written term in every mode; that is §3.1, not a fallback.
* Lines mentioning a `$_fix_` symbol in the whole log: 82 legacy, 44 with the reader alone, 6 with both (the six belong to `man` and `col`).

### Existing tests

* `make quicktest` passes with either patch.
* `make test-extraction` stops at four assertions of `tests/plugin/check-extraction-transl.sh` that pin the legacy shape (`even translation emits odd sibling zero equation` and three like it). The patches replace them by the new shape: the successor equation names the sibling and no `$_fix_…_odd`/`$_fix_…_even` symbol exists. With that, the suite passes, including the ATP consistency canaries and the `hammer` goals over `even`/`odd` in `extraction_matches.v`.
* `existing-tests.tsv` (definition-side patch, on against off): twelve translation test files, fresh identifiers normalized. The only differences are in the `even`/`odd` fixture: two equations now name the sibling and the four equations over fresh symbols are gone. The other 625 axiom lines and every other line are identical.

## Limits

* Hand-written fixtures at one revision; no prover run and no corpus count of mutual blocks.
* No `Hammer` option, so on/off/on within one process is untested.
* A sibling constant outside the owner's module, or named differently from its binder, is not found. That is safe (the fresh symbol stays) but not counted.
* Cofixpoint blocks take the same path in the prototype and were not exercised.
* Translation time was not measured. The lookup forces at most one definition per component of a mutual block.
