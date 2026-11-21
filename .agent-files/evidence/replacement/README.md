# Same-name, in-place guard omission on the nine frozen eligible inputs

**Two distinct omission-only E wins; both exact cores reconstruct natively.** No baseline-only wins, common solves, or Vampire solves. This is a matched ATP and offline reconstruction experiment, not a plugin implementation or an end-to-end benchmark.

| Budget | Prover | Base theorems / 27 | In-place theorems / 27 | Both / base only / omit only / neither |
|---|---|---:|---:|---|
| 2 s | E | 0 | 6 | 0 / 0 / 6 / 21 |
| 2 s + 1500 processed-clause limit | E | 0 | 6 | 0 / 0 / 6 / 21 |
| 2 s | Vampire | 0 | 0 | 0 / 0 / 0 / 27 |
| 2 s + 1500 activation limit | Vampire | 0 | 0 | 0 / 0 / 0 / 27 |

In all three rounds under both budgets E proved `e5-g08` (fin successor decomposition) and `e10-p01` (strip two ev successors) with omission only. In the clause-limited runs E reported 318 and 687 processed clauses respectively; both corresponding baselines hit the user resource limit. All twelve proof streams name the same-name inverse and the conjecture. The other seven cases did not refute in either arm. Each E budget had baseline 21 ResourceOut / 6 GaveUp; omit 15 ResourceOut / 6 GaveUp / 6 Theorem. Vampire reached its activation or time limit in every run. No outer kills, countermodels or ContradictoryAxioms. The same two goals won in the earlier append-only `../eligible` run: its extra guarded root and suffixed label are **not required** for these observed wins. Neither proof occurrence nor a resource cutoff establishes logical necessity.

**What changed:** one original outer `Nat(i) =>` removed in place per file, no append, no label or ordinal change. `manifest.tsv` identifies old record position, inverse ID, guard, counts and whole-input hashes. `run.py` validates the frozen base and append files against `../eligible/inputs.sha256`, uses only the nine positive rows in `../eligible/records.tsv`, and checks the edited body against the archived admitted suffix. Everything else (including the conjecture, every vec inverse and every consequent guard) stays byte-for-byte in its original position. Six fin edits (including collateral fin in vec probes), three ev edits; no broader inference of eligibility. Both arms read the same problem basename. No regenerated selection, rewritten proof names or persistent copies of the inputs.

**Native replay:** `cores.tsv` identifies every successful log, with hash of the verbatim `file(` lines and premise IDs. Six successes per goal share one core; for each distinct core `replay.py` passes a complete original E output unchanged through the installed `hammer_hook` (`eprover-knn-1024`, original goal/binders, default ClearUnused on, ReconstrLimit 1). Both succeeded (`Hook.log`); no owner remapping or disabling clearing. The hook runs tactics in a child and aborts the parent goal. Separately `Proofs.v` closes both via the reported tactic plus the native inversion owner; `Proofs.log` reports only `Eqdep.Eq_rect_eq.eq_rect_eq` for fin, closed under the global context for ev. `rocqchk Proofs` succeeded (`check-tail.log`). No omission axiom enters the Rocq proofs.

**Reproduce** from this directory with the frozen sibling `eligible/` and `paired/source/` evidence, local installed Rocq/Hammer and ATP binaries (`environment.txt`):

```
python3 run.py
python3 report.py > summary.txt
python3 replay.py
```

`results.tsv` has all 216 executions: order within pair, pinned CPU, raw status, exit, wall cutoff, elapsed seconds and compressed full log. Four lanes on CPUs 0–3, same lane for each pair through all rounds; seeded order, alternating first arm. Same serial E/Vampire strategies and native budgets as `../eligible/run.py`; 6 s outer cutoff. Output bytes and wall times can vary by run. Temporary problem files and Rocq products are discarded. `summary.txt` shows all per-case solve bits. These selected, related 1024-prediction problems and deterministic repetitions do not estimate general success rates, safety or speedup. This isolates the file-level replacement, not an implemented selector or the cost of translation.
