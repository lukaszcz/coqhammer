# Stage 2H applicability, not soundness or performance

**Nine real goal slices, 51 delivered generic inverse occurrences: 6 eligible, 36 rejected/no-op, 9 unknown.** Four slices contain an eligible inverse. Counting each qualified family once gives 2 / 16 / 6 of 24 respectively. Counting only the 29 inverses with at least one outer guard gives **6 / 14 / 9**. In left-to-right guard positions, **9 eligible, 33 rejected, 11 unknown** of 53. These are conservative manual audit labels, not predictions of ATP success, derived rules, or an implementation's admissions. Unknown means keep, not a positive or a proven impossibility. The nine positive *guards* permit at most six additional inverses in these slices (one combined omission per inverse).

|Source (3 goals each)|Inverses|Eligible|Reject/no-op|Unknown|
|---|---:|---:|---:|---:|
|tests/plugin/arith.v|8|1|7|0|
|tests/plugin/lists.v|25|0|18|7|
|Stdlib/Vectors/Fin.v|18|5|11|2|

## What was counted

Each `$_inversion_` axiom in the nine unedited final `Hammer_dump` files counts once **per problem**. `records.tsv` gives the file and exact line, family, labels for the outer guards in printed order (blank = none), inverse decision and reason. Exclude the subject/family premise, proofs inside constructor alternatives, conjecture, definitions, bridges and typing axioms as candidates. Use bridges to establish representation, not as inverse typing theorems. Count an inverse as eligible if any guard is eligible; otherwise unknown if any guard unresolved; otherwise reject. A known instantiation-dependent subject representation/mask vetoes that inverse as a whole under the conservative reading of PLAN.md §2H. This does not mean every slot disappears. No closure/lambda guards enabled; dependent types enabled.

* **Positive ground truth:** `Corelib.Init.Peano.le (n:nat) : nat -> Prop` (Corelib `Init/Peano.v`): parameter and index both force the rigid `nat` type; both appear, in order, in `p(le_$a2(n,m))`. Check `$adef_Corelib.Init.Peano.le_$a2` and `$tdef_Corelib.Init.Datatypes.nat` in the same slice. No polymorphic slot, projected carrier or term normalization. `FinSample.t : nat -> Set` (verbatim declaration in `FinSample.v`): the one index is rigid, both constructors retain informative data, no instantiation-dependent parameter. The delivered `$tdef_FinSample.t` identifies `t_$t(i,x)` with membership of **x** at `t_$a1(i)`; `$adef_FinSample.t_$a1` identifies the application. Only drop `Nat(i)`; retain the subject and all branch guards. In neither case is the omission justified by FOL entailment.
* **22 no-ops:** 14 with only ordinary subject membership, 8 with expanded subject and no outer guards. Among the other 14 rejected inverses: 3 `sumbool` expanded enums, 3 `sig` projected carriers, 2 `option` and 3 `sumor` whose regular generic memberships turn into expanded enums at proof instantiations, 1 `prod` becoming a proposition, and 2 `List.Add` with a disappearing argument. See `instance-*.p`: these are final writer diagnostics of **additional, explicitly constructed uses of real declarations**, not extra observations in the nine goals.
* **Mixed/erased example that matters to this corpus:** both delivered Add inverses have arity 4, with a visible slot for `a:A`. Source `Stdlib/Lists/List.v`: `Inductive Add (a:A) : list A -> list A -> Prop`. Compare `instance-add-data.p` (`Add_$a4(nat,n,l,r)`) to `instance-add-proof.p` (proof binder represented by a proposition premise, `Add_$a3(True,l,r)`). Looking only at the two inverses would miss this. The known mixed-mask veto accounts for 2 real inverse occurrences / 8 outer positions; instantiation-dependent representation of option/prod/sumor accounts for another 6 inverses / 10 positions. These are counts of candidates affected by witnesses, **not** claims that the counterinstance was selected in those goal slices.
* **Unknown:** 3 `list`, 2 `Pol` (different modules), 1 `Exists`, 1 `NoDup`, 2 `ex`. We have not established the full specialization/mask audit for these parameterized heads. `instance-list.p` is a retaining example, not a universal proof. Predicate/function guards on `Exists` and `ex` are individually rejected; presence of other unaudited positions leaves these inverses unknown. The positive tally deliberately understates potential coverage rather than counting every textual variable occurrence.
* **Adversarial diagnostics, separate denominator:** `Controls.v` emits 8 diagnostic files, of which exactly 3 have an inverse: 0 E / 3 R / 0 U. `mixed` has a superficially covering atomic generic predicate but a proof binder disappears (`control-mn.p` vs `control-mp.p`, a2/a1); `indexed` already has expanded equality membership and constructor `mk` changes a2/a1 in data/proof uses. `fixed` loses its proof binder from the generic quantifier list (`p(P)` remains); its subject is a conjunction of equalities, not a family atom. Never count occurrences in those equalities as coverage. The other 5 files are instance witnesses, not additional candidates. No hand-edited FOF or invented inverse formulas.

## Sampling and reproduction

Revision `d9b96b81f51a0f7b70ae38b709bb5e9f1070f50f`, workspace-installed plugin, rocq-core/stdlib 9.2.0, OCaml 5.3.0. `generate.py` copies the first three lemma statements from each test file, retaining imports and aborting each goal after dumping (previous test lemmas absent; not the original sequential proof contexts). `fin.py` instruments the first three Lemma proofs of the installed Stdlib Fin.v prefix; preceding original definitions and proofs retained, logical module renamed FinSample. Dumps taken at proof entry before tactics. kNN, 32 predictions, one selected slice per goal, not hammer's greedy/minimized schedule. All nine requested dumps succeeded. The six test goals cover tiny, related regression statements; the Fin module was deliberately chosen to include indexed data. Consecutive proofs share declarations and slices are correlated. No random sampling, MathComp/large development coverage, replay or on/off timing; do not extrapolate these proportions, or treat repeated le/Fin as independent family discoveries.

From this directory in the workspace switch:

```
sha256sum -c SHA256SUMS     # archived bytes: 9 goal + 6 real-instance + 8 control dumps
python3 count.py            # records.tsv and per-problem totals (saved in summary.txt)
# Regenerate if desired (overwrites dumps); predictor selection and fresh IDs can affect hashes:
python3 generate.py
python3 fin.py
COQHAMMER_DUMP_DIR=$PWD rocq c Instances.v
COQHAMMER_DUMP_DIR=$PWD rocq c Controls.v
```

`count.py` tabulates the human-labeled frozen corpus and checks the positive variable positions/bridge labels, not a general FOF parser, decision procedure or instruction to drop guards in other slices. Re-audit changed inputs; the hashes identify the evidence actually counted.
