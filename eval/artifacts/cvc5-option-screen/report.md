# cvc5 option screen

Which options should cvc5 run with? None beyond `--tlimit-per` and `--dump-unsat-cores`: the best option set proves 808 problems against 805 and 807 for two runs of the default, and the problems it gains over the first default run are no more than the second default run gains over it.

## Scope

cvc5 1.4.2 at commit `934780195888dfc8979c5372dad73567a050c854`, run by the `cvc5` rule of `atp/Makefile` with `TIM=10`, 12 jobs, and the arm's options in `CVC5_OPTS`. The sample is 1,700 SMT-LIB problems: 170 goals, each at the ten premise settings ({knn,nbayes} x {32,64,128,256,1024}). Goals were generated through the harness from all seven confirmation corpora and sampled in proportion to corpus size with at least ten per corpus: stdpp 71, dependent-stdlib 36, stdlib-regression 23, and 10 each from color-vector, dependent-slice, equations-examples and external-equations. Within a corpus the goals with the smallest SHA-1 of `corpus/goal` were taken.

## Result

"Gave up" is an `unknown` answer; "killed" is a run stopped by `htimeout` one second after the limit. The last two columns count problems against the first default run.

| `CVC5_OPTS` | proved | gave up | killed | proved, default did not | default proved, this did not |
|---|---:|---:|---:|---:|---:|
| (default) | 805 | 558 | 337 | | |
| (default, second run) | 807 | 584 | 309 | 3 | 1 |
| `--enum-inst` | 807 | 568 | 325 | 4 | 2 |
| `--enum-inst --no-e-matching` | 466 | 850 | 384 | 0 | 339 |
| `--enum-inst --multi-trigger-when-single` | 788 | 612 | 300 | 11 | 28 |
| `--enum-inst --trigger-sel=max` | 798 | 583 | 319 | 17 | 24 |
| `--enum-inst --pre-skolem-quant=on` | 788 | 597 | 315 | 13 | 30 |
| `--enum-inst --inst-when=full-last-call --term-db-mode=relevant --multi-trigger-linear` | 808 | 573 | 319 | 3 | 0 |
| `--enum-inst --decision=internal --simplification=none --no-inst-no-entail --no-cbqi` | 641 | 371 | 688 | 3 | 167 |

The best arm proves 808: 3 more than the first default run and 1 more than the second. Against the first run it gains 3 problems and loses none, while the second default run gains 3 and loses 1, so its gain is within what rerunning the default produces. No arm answered `sat`. All nine arms together prove 839 problems, so the option sets that lose overall still reach some problems the default does not; that is a reason for a second cvc5 strategy in the schedule, not to change the default one. The schedule adds `--enum-inst --trigger-sel=max` as that strategy, `cvc5max` (see `eval/artifacts/cvc5-schedule`).

The machine was shared with another workload (load average about 20) throughout, which is why the default was run twice.
