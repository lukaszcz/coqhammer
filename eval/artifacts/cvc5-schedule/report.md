# Greedy schedule with cvc5

Derivation of `greedy_predictor_sequence` in `src/plugin/hammer_main.ml` after
CVC4 was replaced by cvc5 1.4.2 and cvc5 with `--enum-inst --trigger-sel=max`
(`cvc5max`, the strategy shown as "CVC5 max-triggers") was added.

## Data

The confirmation grid (`eval/run-confirmation-grid.sh -j 12 --compile-timeout
43200`) at commit a85b3e9: five provers (eprover, vampire, z3, cvc5, cvc5max) ×
10 premise settings (knn and nbayes, 32 to 1024), TIM 10 s.

- Six corpora ran through the grid, with reconstruction: stdlib-regression
  (1,131 goals), dependent-stdlib (1,776), color-vector (312),
  equations-examples (83), external-equations (49), dependent-slice (13): 3,364
  goals.
- stdpp (3,571 goals) was stopped inside the grid to meet the deadline.
  Generation and 12 cells (all provers at knn-32 and knn-64; eprover and vampire
  at knn-128) ran in the grid at 12 jobs; the other 38 cells ran on the grid's
  generated problems through `eval/atp/Makefile` at 24 jobs. stdpp has no
  reconstruction: a goal counts as covered when the prover reports
  `SZS status Theorem`. On the six reconstructed corpora, choosing the 23 slots
  by ATP success instead of reconstruction covers 1,789 instead of 1,795
  reconstructed goals, so the proxy changes little.

## Coverage

Goals covered by a prover at any premise setting (reconstructed for the six
corpora, ATP success for stdpp), out of 6,935.

| prover | six corpora | stdpp | all |
|---|---:|---:|---:|
| cvc5 | 1,715 | 1,515 (42.4%) | 46.6% |
| cvc5max | 1,700 | 1,496 (41.9%) | 46.1% |
| vampire | 1,646 | 1,213 (34.0%) | 41.2% |
| eprover | 1,558 | 1,020 (28.6%) | 37.2% |
| z3 | 1,378 | 721 (20.2%) | 30.3% |

## Schedule

Greedy cover over (prover, premise) cells; ties go to the larger cell, then to
the earlier prover and premise setting. The plugin stores the greedy order of
all 50 cells and skips those whose prover is unavailable. Each round runs the
first GSMode (default 8) untried slots in parallel, and a further round starts
only after a reconstruction failure (at most ReconstrRetries, default 3), so the
first 8 available slots decide whether an ATP proof is found. The table lists
the first 23 slots; each later slot adds at most one goal. Cells 31–50 add no
goal when all provers are present; their order (by cell size) matters only when
provers are missing.

| slot | prover | premises | new goals | covered |
|---:|---|---|---:|---:|
| 1 | cvc5max | knn-128 | 2,761 | 39.8% |
| 2 | cvc5 | knn-256 | 229 | 43.1% |
| 3 | cvc5 | knn-64 | 129 | 45.0% |
| 4 | vampire | nbayes-256 | 90 | 46.3% |
| 5 | cvc5max | knn-32 | 37 | 46.8% |
| 6 | vampire | nbayes-1024 | 32 | 47.3% |
| 7 | cvc5 | nbayes-128 | 21 | 47.6% |
| 8 | cvc5max | knn-64 | 14 | 47.8% |
| 9 | cvc5 | knn-1024 | 14 | 48.0% |
| 10 | cvc5max | knn-256 | 12 | 48.1% |
| 11 | vampire | nbayes-128 | 11 | 48.3% |
| 12 | cvc5 | nbayes-256 | 8 | 48.4% |
| 13 | cvc5 | nbayes-64 | 8 | 48.5% |
| 14 | vampire | knn-128 | 5 | 48.6% |
| 15 | vampire | knn-1024 | 5 | 48.7% |
| 16 | cvc5 | knn-128 | 4 | 48.7% |
| 17 | cvc5 | nbayes-32 | 4 | 48.8% |
| 18 | eprover | knn-32 | 4 | 48.9% |
| 19 | cvc5max | nbayes-128 | 2 | 48.9% |
| 20 | vampire | knn-256 | 2 | 48.9% |
| 21 | vampire | nbayes-64 | 2 | 48.9% |
| 22 | eprover | knn-1024 | 2 | 49.0% |
| 23 | z3 | nbayes-128 | 2 | 49.0% |

The tail is within noise; the first ten slots carry 48.1 of the 49.0 points.
The machine was shared during the runs (load average up to about 50), so
timing-sensitive results are less precise than in a quiet run.

### Missing provers

Coverage of goals on the evaluation data. "@8" is the first batch of 8 parallel
slots, which decides ATP success; "@23" is the first 23 slots, the length of
the previous schedule. "before" is the 23 slots listed above, a schedule cut
off after slot 23, with the missing provers' slots dropped; it is not the CVC4
schedule this change replaces, whose cells were not measured. "after" is the
50-cell order with them skipped; "recomputed" is the greedy schedule recomputed
for exactly the available provers. "no cvc5" removes both cvc5 and cvc5max:
they run the same binary and `Unset Hammer CVC5` disables both.

| available | before @8 | before @23 | after @8 | after @23 | recomputed @8 | recomputed @23 |
|---|---:|---:|---:|---:|---:|---:|
| all | 47.8% | 49.0% | 47.8% | 49.0% | 47.8% | 49.0% |
| no cvc5 | 40.6% | 40.9% | 40.6% | 42.7% | 41.5% | 42.8% |
| no Vampire | 47.0% | 48.2% | 47.0% | 48.4% | 47.4% | 48.5% |
| no E | 47.8% | 48.9% | 47.8% | 49.0% | 47.8% | 49.0% |
| no Z3 | 47.8% | 49.0% | 47.8% | 49.0% | 47.8% | 49.0% |
| only Vampire | 39.8% | 39.8% | 40.5% | 41.2% | 41.0% | 41.2% |
| only E | 32.2% | 32.2% | 36.7% | 37.2% | 36.7% | 37.2% |
| only Z3 | 20.0% | 20.0% | 30.3% | 30.3% | 30.3% | 30.3% |
