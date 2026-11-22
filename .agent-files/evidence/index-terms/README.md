# Function-valued constructor indices are emitted over anonymous lifts

Reproduce here with the installed workspace switch (`f845ace`; `src` has no diff from `ba29cd0`; Rocq 9.2):

```sh
rocq c IndexTerms.v > dump.log
```

`IndexTerms.v` declares four families whose constructor result indices are not bare constructor terms and prints their declaration bundles with `Hammer_transl`. `dump.log` is the unedited output. No prover was run: this records the shape of the emitted formulas, not a solve rate. The design note's probe (§10.4) measured 0 of 4 prover cells on such an inverse as emitted and 2 of 4 once the equation named the source function.

| Declaration | Constructor axiom (introduction) | Index equation in `$_inversion_` (elimination) |
|---|---|---|
| `mk2 : app2 (n + m)` | lifted typing `$_type_94`, unfolding to `app2(add(n,m))` | `i = $_fix_35(i, n, m)` |
| `mk3 : app3 (S n + m)` | lifted typing `$_type_156`, unfolding to `app3(add(S(n),m))` | `i = S($_fix_35(i, n, m))` |
| `join : vec A (n + m) -> joined A (m + n)` | lifted typing `$_type_452`, field and result over `add` | field guard `HasType(x, vec(A, add(n,m)))`, but `i = $_fix_223(A, i, n, m, m, n)` |
| `st : stepv (n * m) (S n + m)` | `stepv(mul(n,m), add(S(n),m))` | `i = $_fix_600(i, j, n, m)` and `j = S($_fix_516(i, j, n, m))` |

What this shows:

* **Introduction and elimination share no function symbol.** `st`'s own axiom names `mul` and `add`; the inverse of the same predicate names two fresh symbols. Each fresh symbol gets its own copy of the fixpoint's equations (`$_fix_35…$O`, `…$S`), and nothing short of induction relates it to the named function that hypotheses and lemmas mention.
* **The fresh symbols take dead context arguments.** `$_fix_35` is applied to the index variable `i`, which its defining equations never read (`$_fix_35(v0, O, v3) = v3`). `$_fix_223` takes `A`, `i` and a first copy of `n, m` the same way. Two lifts of one source function in different contexts are therefore different terms.
* **Normalization does expose constructor heads.** `S n + m` becomes `S(…)`, which matching wants; only the stuck remainder loses its name.
* **Field types are unaffected.** `Coq_typing.destruct_type_eval` reifies binder types unevaluated and evaluates only the result application, so the defect is confined to result indices.

Cause, read from the source: `Coq_typing.destruct_type_app` evaluates the constructor's result type to normal form. `eval` unfolds a named fixpoint to its `Fix` value, and a stuck application reifies as that anonymous `Fix` applied to its arguments (`coq_typing.ml`, `apply_args`), which `convert` then lifts under a fresh name. `Coqterms.whnf_head` behaves the same way after one unfolding step (`fix_iota` substitutes the block for the recursive name). The readers are `mk_inversion`, `mk_prop_inversion` and `Coq_erasure.constructor_index_data`.

Limits: four hand-written declarations at one revision; no prover run, no corpus count of families with computed result indices. The dead-argument behaviour is recorded as observed, not analysed.
