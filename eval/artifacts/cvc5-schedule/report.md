# Greedy schedule with cvc5

Derivation of `greedy_predictor_sequence` in `src/plugin/hammer_main.ml` after
CVC4 was replaced by cvc5 1.4.2 and cvc5 with `--enum-inst --trigger-sel=max`
(`cvc5max`, the strategy shown as "CVC5 max-triggers") was added.

## Data

The confirmation grid (`eval/run-confirmation-grid.sh -j 12 --compile-timeout
43200`) at commit a85b3e9: five provers (eprover, vampire, z3, cvc5, cvc5max) ×
10 premise settings (knn and nbayes, 32 to 1024), TIM 10 s.

- Six corpora ran completely, with reconstruction: stdlib-regression (1,131
  goals), dependent-stdlib (1,776), color-vector (312), equations-examples (83),
  external-equations (49), dependent-slice (13): 3,364 goals.
- stdpp (3,571 goals) was cut short to meet the deadline. Generation and 12
  cells (all provers at knn-32 and knn-64; eprover and vampire at knn-128) ran
  on all goals at 12 jobs. The other 38 cells ran through `eval/atp/Makefile` at
  24 jobs on a seeded random sample of 1,200 goals (`random.Random(20261218)`).
  stdpp has no reconstruction: a goal counts as covered when the prover reports
  `SZS status Theorem`. On the six complete corpora, choosing the 23 slots by ATP
  success instead of reconstruction covers 1,789 instead of 1,795 reconstructed
  goals, so the proxy changes little. Empty (overrun) cvc5 outputs and proved
  counts in the sampled cells match the trends of the full-corpus cells.

## Coverage

Goals covered by a prover at any premise setting (reconstructed for the six
corpora, ATP success on the stdpp sample); the weighted total counts each
sampled stdpp goal 3,571/1,200 times.

| prover | six corpora | stdpp sample | weighted |
|---|---:|---:|---:|
| cvc5 | 1,715 | 510 (42.5%) | 46.6% |
| cvc5max | 1,700 | 500 (41.7%) | 46.0% |
| vampire | 1,646 | 416 (34.7%) | 41.6% |
| eprover | 1,558 | 354 (29.5%) | 37.7% |
| z3 | 1,378 | 240 (20.0%) | 30.2% |

## Schedule

Greedy cover over (prover, premise) cells with the same weights; ties go to the
larger cell, then to the earlier prover and premise setting. The plugin keeps the
previous 23 slots; slots after the 23rd add at most one weighted goal each.

| slot | prover | premises | new (weighted) | covered |
|---:|---|---|---:|---:|
| 1 | cvc5max | knn-128 | 2741.3 | 39.5% |
| 2 | cvc5 | knn-256 | 236.6 | 42.9% |
| 3 | vampire | nbayes-128 | 145.5 | 45.0% |
| 4 | cvc5 | knn-64 | 88.6 | 46.3% |
| 5 | vampire | nbayes-1024 | 42.7 | 46.9% |
| 6 | cvc5 | nbayes-32 | 32.8 | 47.4% |
| 7 | cvc5 | nbayes-128 | 17.9 | 47.7% |
| 8 | cvc5max | nbayes-256 | 15.9 | 47.9% |
| 9 | vampire | knn-64 | 13.9 | 48.1% |
| 10 | cvc5max | knn-64 | 10.9 | 48.3% |
| 11 | cvc5 | knn-1024 | 9.9 | 48.4% |
| 12 | cvc5max | knn-256 | 7.0 | 48.5% |
| 13 | cvc5 | knn-128 | 7.0 | 48.6% |
| 14 | cvc5 | nbayes-64 | 6.0 | 48.7% |
| 15 | vampire | nbayes-256 | 5.0 | 48.8% |
| 16 | vampire | nbayes-32 | 5.0 | 48.8% |
| 17 | eprover | knn-1024 | 4.0 | 48.9% |
| 18 | cvc5max | nbayes-32 | 3.0 | 48.9% |
| 19 | vampire | knn-128 | 2.0 | 49.0% |
| 20 | eprover | knn-32 | 2.0 | 49.0% |
| 21 | z3 | nbayes-128 | 2.0 | 49.0% |
| 22 | cvc5max | nbayes-128 | 1.0 | 49.0% |
| 23 | cvc5 | nbayes-256 | 1.0 | 49.0% |

The tail is within sampling noise; the first ten slots carry 48.3 of the 49.0
points. The machine was shared during the runs (load average up to about 50),
so timing-sensitive results are less precise than in a quiet run.
