# Restricted Stage 2H replay on nine frozen 1024-prediction problems

**Result: two distinct H-only ATP wins with E, none with Vampire.** In each of three rounds, under each budget, E proved e10-p01 (strip two ev successors) and e5-g08 (fin successor decomposition) only with H. Every one of the 12 E refutations is `Theorem`, names the added record and uses the conjecture. None is `ContradictoryAxioms`. No other problem refuted in either arm. These are two goals, not twelve independent wins; there is no reconstruction or speedup measurement here.

| Budget (per invocation) | Prover | base successes / 27 | H successes / 27 | paired both / base only / H only / neither |
|---|---|---:|---:|---|
| 2 s native | E | 0 | 6 | 0 / 0 / 6 / 21 |
| 2 s native | Vampire | 0 | 0 | 0 / 0 / 0 / 27 |
| same + 1500 main-loop limit | E | 0 | 6 | 0 / 0 / 6 / 21 |
| same + 1500 main-loop limit | Vampire | 0 | 0 | 0 / 0 / 0 / 27 |

216 finished invocations; no outer kill. In each E budget base had 21 ResourceOut, 6 GaveUp; H had 15 ResourceOut, 6 GaveUp. Vampire single-strategy output did not print SZS status: all 54 time-only runs explicitly terminated on time, all 54 clause runs on activation limit. Neither these nor GaveUp are countermodels. The E clause-limited winning H searches reported 643 processed (p01) and 799 (g08) each round; baselines hit the user limit. The settings limit main-loop work, not final proof length; E's total processed statistic can exceed 1500, Vampire reports 1501 activations started on cutoff. Counts aren't commensurate across engines.

## Which records overlap, and why are they admissible?

Scope is the intersection of the archived paired experiment's changed inverses and the narrow, positively identified Stage 2H shapes, **not** a search for further inverses in the 1024-prediction slice. The prefix is the entire byte-identical baseline including conjecture. Do not remove even the guarded vec axiom. Every H suffix is one fresh axiom with the plan's `$heuristic` label. No replacement, patterns, local facts, changes to selection, or support imported from other slices. The `$heuristic` formula body matches the corresponding historical stripped inverse exactly, not the historical label. `records.tsv` identifies each decision by case, original line/ID/hash and for additions the actual omitted guard and new ID/hash. `overlap.tsv` gives the fraction of historical changed records retained and identifies supporting bridges by line/ID for each addition. No exact duplicate body in the baseline; this is a syntactic comparison, not an independence proof.

| Probe(s) | Goal | Historical edits per probe | Admitted per probe | Reason |
|---|---|---|---|---|
| e5-g03, g04, g09, g10 | vec | fin + vec | fin only | fin is delivered background even in vec probes |
| e5-g05, g08 | fin | fin + vec | fin only | no heuristic for collateral vec |
| e10-p01, p02, p03 | ev | ev | ev | fixed unary nat index |

9 of 15 historical record edits overlap (6 fin and 3 ev); none of the 6 vec edits does. e9's two 64-prediction dumps are excluded. See `../paired/source/{e2-Defs,e10-EvDefs}.v` for source telescopes. For fin : nat → Set, the outer Nat(i) variable is exactly the direct, informative index in the binary membership predicate `fin$t(i,x)`. Its `$tdef` identifies membership of x in `fin$a1(i)` and its `$adef` identifies that application. For ev : nat → Prop the retained unary predicate `ev$a1(i)` corresponds by its `$adef` to predicate application at i. Both force the same monomorphic, rigid nat source slot as the omitted antecedent. No proof/data choice depends on instantiation. In each case keep the family/subject atom, all existential field guards, equations and recursive conditions verbatim. By contrast vec has A : Type and an A-typed payload; this archive does not certify an instantiation-invariant representation/mask. Decline the **whole** vec record, not just its Type(A) deletion. This emulates the option-on, dependent-translation, closure/lambda-guards-off setting (archived drivers do not override the defaults); no runtime option/provenance sidecar or implemented selector was tested. Coverage justifies *heuristic eligibility*, not inverse typing or FOL derivability.

## Reproduction and limits

In this directory, with the sibling paired archive and the binaries identified in `environment.txt`:

```
sha256sum -c sources.sha256
python3 run.py                 # regenerates inputs, results, logs and decisions
sha256sum -c inputs.sha256
python3 audit.py > overlap.tsv
python3 report.py > summary.txt
```

`summary.txt` also lists all 36 goal/prover/budget cells with success bits by round. `results.tsv` records order, affinity, raw SZS, exit and elapsed wall seconds; `diagnostics.tsv` extracts explicit reasons, available work counters and H name in printed refutations. `logs/` retains full combined streams. Commands and seeded assignment/order are in `run.py`. Four workers pinned separately to logical CPUs 0–3 (four different physical cores); same lane for both adjacent arms and repetitions, first arm alternates each round. One serial strategy per process (E `--auto`, Vampire `--mode vampire --cores 1`); separate 6 s wall cutoff. No claim of exclusive hardware, identical native time accounting, or constant clock. These are inexpensive fixed settings, not the earlier portfolio, 10 s budget or label scheme. Performance differences from `paired/` cannot be attributed solely to excluding vec. The matched trials measure search conditional on these files/strategies, not general ATP power. Labels, ordering, extra clauses and automatic strategy decisions can affect search; proof occurrence does not prove necessity. Selected small related problems and repeated deterministic searches are not a held-out statistical sample. No baseline wins here to estimate common-solved speedup; this experiment alone cannot establish safety, a kernel-checked gain or a default-policy decision.
