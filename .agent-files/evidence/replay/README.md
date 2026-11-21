# Core use and reconstruction: ev / fin probes

**Yes to bounded ATP wins with the appended heuristic in the actual refutation. No to a uniform reconstruction win.** The two comparisons below are different experiments. Neither is an implemented Rocq translation pass. No ATP output was promoted from `ContradictoryAxioms` to `Theorem`.

## 1. Archived paired problems: append only the guard-free generic inverse (H)

`paired.py` checks the unchanged file is a byte prefix and records SHA-256 in `paired.tsv`; originals are `../paired/inputs/`. `fixed.py` runs E with `-R --auto`, 6 CPU seconds, 512 MB, and a processed-clause bound; `paired-proofs/` contains complete prover output. `fixed.tsv` records the actual TSTP `file` leaves, not a search over axiom names printed in an input listing. These are proof dependencies, not necessarily minimal sets. Bounds were explored to expose differences, not pre-registered or representative of production performance.

| Probe | Fixed-budget observation | Reconstruction through installed plugin (`paired-hook.log`) |
|---|---|---|
| e10-p01: `ev (S (S n)) -> ev n` | E at 2,000 **and** 8,000: unchanged `ResourceOut`, append `Theorem`, append minus `h` `ResourceOut`. Five leaves: H(ev), O/S discrimination, S injectivity, `h`, conjecture. | **Raw** E proof filter: hook success `qblast` under default clearing. Manually alias H(ev) to the ordinary ev inversion name: also succeeds, `hauto lq: on`. Raw success does not show the hook understood the H label; `qblast` also works directly on this goal. |
| e10-p03: four S's | Both variants `ResourceOut` through 8,000 under the fixed strategy; not a win at that budget. The separate `../paired/logs/e10-p03.append.E.gz` scheduled run returns `Theorem` with the same five leaf owners. Its paired unchanged run was killed (`NoStatus`, not a logical negative). | Actual scheduled E core: raw `qblast` succeeds, manual inversion alias succeeds. |
| e10-p02: `ev 1 -> False` | Fixed-strategy E has no result within either bound. Scheduled Vampire refutes the local context using H(ev), see filtered `atp/o/vampire-knn-32/archiveEvOne.p`. | `ContradictoryAxioms`: hook skips it. Manual family-directed proof closes; see below. |
| e9-g05: `fin 0 -> False` | E at **500**: unchanged `ResourceOut`, append `ContradictoryAxioms`, append minus `$_typeof_x` `ResourceOut`. Leaves H(fin), O/S discrimination, S application bridge, `$_typeof_x`, **no conjecture**. At 2,000 both refute; unchanged uses the guarded inverse and O typing. | E contradictory proof is not eligible. On the **same** inputs Vampire at 1s reports `Theorem` for both. Raw baseline and append Vampire hooks both **fail**. Manually aliasing H(fin) alone also fails. Keeping hypotheses (`Unset Hammer ClearUnused`) succeeds both raw (`hfcrush`) and mapped (`hauto`). Removing an impossible inhabitant from the Rocq context is not harmless. |
| e5-g05 (larger slice) | Fixed runs do not solve either. Separate paired 10s Vampire append proof contains `$_paired_H_Defs.fin` and `$_typeof_x` amid arithmetic leaves; unchanged `Timeout`. The append also includes H(vec); this does not mean H(vec) occurs in the core. | `ContradictoryAxioms`: hook skips; no plugin replay success counted. |

`paired-hook.sh` installs the prover's normal `file(...)` / SZS filter in the evaluation fixture. Raw means the reported names and statuses are untouched. Mapped files differ by a **manual owner alias**, not a prover proof of equivalence or the output of a provenance mechanism. `hammer_hook` uses a fork, so a hook success records a tactic search result, not a saved `Qed`. No hook `.out` for a skipped status is not a failed tactic attempt. At 1s Vampire or 256 clauses E there are also many no-results (`paired.tsv`); resource exhaustion never establishes satisfiability.

## 2. Fresh 32-prediction dumps: stronger specialized-pattern stress test

`EvDump.v` / `FinDump.v` produced `p01.p`, `p02.p`, `p03.p`, `g05.p`. `run.py` leaves those records intact and appends **one hand-written fiber pattern**, NOT the archived H formula or a checked extraction. For p01/p03 it is the unguarded rule `ev(SS(X)) => ev(X)`; p02 and g05 prohibit the impossible closed fibers. Each is tested on the full selected slice, against unchanged and append-minus-local. E's 8/32/256-clause results and complete proofs are in `results.tsv`, `proofs/`.

* At 256, p01/p03 change from `ResourceOut` to `Theorem` and both cores use the specialized name and `h`. Neither wins at 8/32. The actual E hook on suffix `$1` errors (`Invalid character '$' in identifier`); rewriting the label to `$_inversion_EvDefs.ev` succeeds. This differs from the opaque `$_paired_H_...` labels in experiment 1.
* At 8 and 32, p02/g05 go from `ResourceOut` to `ContradictoryAxioms`; by 256 both baselines already refute. The g05 specialized proof uses **only** the appended axiom and `$_typeof_x`. All four drop-local controls are `ResourceOut` at every budget. The p01 baseline status and p02/g05 contradictory statuses were passed unchanged to the hook; none triggered reconstruction (`hook.log`).

## Independent Rocq check and reproduction

`Replay.v` proves the original goals, not the TPTP theories. Two literal raw-archive `qblast` proofs, two manual `hauto lq: on inv: ev` proofs (the mapped hook's logged shorthand alone fails), and manual `hauto inv: ev/fin` for the impossible contexts. `Fail solve` checks guard against mistaking an unclosed goal for success, including clearing `h`/`x`. `rocq c Replay.v` succeeds, all six `Print Assumptions` report **Closed under the global context**, and `rocqchk -silent Replay` exits 0 (`replay.log`, `check.log`). No appended FOL axiom is declared in Rocq. Kernel checking these theorems does not certify the FOL strengthening.

From this directory in the workspace switch (`versions.txt`), with sibling `paired` artifacts available:

```
for f in EvDefs Defs EvDump FinDump; do rocq c "$f.v" || exit 1; done
python3 run.py && bash hook.sh
python3 paired.py && python3 fixed.py && bash paired-hook.sh
rocq c Replay.v && rocqchk -silent Replay
```

Runtime-dependent schedules may change leaves/status (especially Vampire at 1s); archived logs and the actual filtered fixtures are retained. No plugin changes, commit, or claim about held-out stability.
