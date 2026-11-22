# Operational implementation details

Part of [PLAN.md](PLAN.md). Sections §10.x refer to the design note. ATP outputs and core names are reconstruction hints, not logical certificates. For an extracted rule, recover the source family, local hypothesis and equality owners from the axiom's name alone (PLAN.md §1, §4); use them for minimization and Rocq reconstruction. There is no per-problem dependency map for owners: a pattern rule is in its family's bundle and a local fact in its hypothesis's bundle in every problem. The evaluation sidecar of S1.1 attributes contradictory cores; it is not an owner map. A reported contradictory status is an alarm; do not claim a verified inconsistency without a checked refutation or independent proof.

## 3. Stage 0 — Reconstruction (§10.2)

Goal: the eleven data-family probes go from 8 to 11 reconstructed, with no
change to any emitted problem.

### S0.1 Names → owners (`atp_names.ml`, `provers.ml`)

* `Atp_names.get_inversions` (`:47`): strip from the first `$` with
  `strip_dollar_suffix` and deduplicate, as `get_typings` does (`:41`). Today
  it returns the raw suffix, so `$_inversion_Foo.vec$3` would not resolve.
* New reader for `$_hinv_<h>$<ind>[$<e>]*`:

  ```ocaml
  type hinv = { hinv_owner : string; hinv_ind : string; hinv_eqs : string list }
  val get_hinvs : string list -> hinv list
  ```

  Split the decoded suffix at `$`; reject empty owner, family or equality
  segments. Hypothesis and inductive names contain no `$`. Recover local
  names without `is_good_dep`'s ASCII initial-letter filter (including
  `$_typeof_` owners); check actual local membership in S0.2.
* `get_inversions` returns the union of the `$_inversion_` subjects and the
  `hinv_ind` of every `$_hinv_` name.
* New `get_owners : string list -> string list`: from the decoded names **before** `get_deps`/`get_prefixed` apply the ASCII filter, collect bare premise IDs (including `δ`), the suffix-stripped subjects of both `$_typeof_` and `$_def_`, and each `hinv_owner` and `hinv_eqs` entry. Exclude reserved/internal names. Resolve candidates by exact local-context lookup (S0.2); never shorten a qualified global to an ID. A local definition is a declaration to keep, not a global constant to unfold.
* `Provers.atp_info` (`provers.ml:7`, `provers.mli`): add
  `owners : string list`; fill it in `get_atp_info` (`:151`).
* `Provers.get_types` (`:127`): strip the `$` suffix on the `$_inversion_`
  branch too, so a pattern-rule name does not raise inside the `try`.
* `Provers.get_atp_deps` (`:184`): add the families named by `$_inversion_`
  axioms, generic or pattern rule, to the concatenated list (a separate
  `atp_info.inversion_premises` field; `info.inversions` stays the hint list).
  Do **not** add a family that occurs only as the `hinv_ind` of a local fact:
  the fact is in `h`'s bundle whether or not its family was selected, and
  adding the family would put an unselected declaration into the minimized
  problem. Hypothesis owners need nothing here: the minimized
  writer adds **all** `hyps` to the selected globals. Test the actual rewrite:
  feed fixed info with only a generic inverse and `$_typeof_h` to the same
  selector and writer used by `minimize`; inspect the new `.p` for the
  family's inverse and `h`'s typing, and absence of an unrelated selected
  global. Repeat for an ordinal and a `$_hinv_` name (real emitted bundles
  when the corresponding rules are enabled and emitted). A successful replay or an unsuccessful minimizer falling
  back to the original info would not test this.

Unit tests, `tests/unit/test_atp_names.ml`:

* `get_inversions ["$_inversion_Foo.vec"; "$_inversion_Foo.vec$3"]` =
  `["Foo.vec"]`.
* `get_hinvs ["$_hinv_h$Foo.vec"]` → owner `h`, ind `Foo.vec`, no equalities;
  `"$_hinv_h$Foo.fam$e1$e2"` → equalities `e1; e2`.
* `get_owners` over a mixed list returns `h`, `e1`, `e2` and the
  `$_typeof_` subjects; `get_inversions` over the same list returns the
  family once.
* A list holding only `$_hinv_h$Foo.vec` gives the hint `Foo.vec` and an
  empty `inversion_premises`; adding `$_inversion_Foo.vec$3` gives
  `inversion_premises = ["Foo.vec"]`.
* A primed hypothesis name (`h'`, which arrives already decoded by
  `decode_thm_name`) survives. Include a Unicode-initial owner, malformed
  empty segments and a qualified global typing that must not retain a local.

### S0.2 Clearing (`hammer_main.ml`)

* `get_tac_args` (`:378`): seed `used_ids` (`:404`) with the members of
  `info.owners` that name a hypothesis of the goal. Decide membership against
  the named context of `env` (`Environ.lookup_named`, guarded by
  `Id.is_valid`), **not** through `Nametab.locate`, which a global of the same
  short name would shadow. The existing closure in `hyps_to_clear` (`:432`)
  then applies unchanged, including dependencies of retained local definitions' bodies and types. Partition local hits before global dependency/definition resolution; do not also unfold a same-short-name global for a local leaf.
* Factor the block shared by `hammer_main_tac` (`:1060–1099`) and the
  evaluation replay in `hammer_hook_tac` (`:1397–1413`) into one function

  ```ocaml
  val reconstruct :
    env -> evar_map -> Proofview.Goal.t -> Provers.atp_info ->
    on_success:(clear:Id.t list -> tactic_name:string -> …) ->
    on_failure:(unit -> …) -> on_batch:(int -> unit) -> unit Proofview.tactic
  ```

  so the interactive path, the replay path and the new diagnostic of S0.4
  cannot drift apart on one reconstruction attempt. Leave live `run_provers`, greedy/choice selection, minimization, preemption bookkeeping and `ReconstrRetries` in the existing outer loop: on reconstruction failure continue with the next eligible attempt as today. Fixed replay tries its supplied output only; it neither minimizes nor substitutes a fresh ATP win.

### S0.3 Evaluate indexed-data `dep: on` preference separately (`hammer_main.ml`, `run_tactics` `:466`)

* Name the batches: bind the eighth list (`:732–736`) as `dep_batch`.
* `dep_second` is true when `inverts` contains an indexed data family: an
  inductive with `mind_nrealargs > 0` whose arity sort is neither `Prop` nor
  `SProp`. Read both from `Inductive.lookup_mind_specif` on the global
  environment. The fields are `mind_sort` and `mind_nrealargs` in the
  installed Rocq 9.2
  (`_opam/lib/rocq-runtime/kernel/declarations.mli:197`, `:219`).
* Experimental arm: `tactics = first :: dep_batch :: rest` when `dep_second`, else today's
  order (move, do not duplicate, batch eight). The first batch and the
  pretactics are untouched: this preserves preference for an axiom-free proof
  **found by that first batch**, not by arbitrary later batches. The
  legacy `Reconstr` batches stay last. Control: current order with identical owner fixes, cores and limits. Compare closures, elapsed time and `Print Assumptions` (especially `eq_rect_eq`) even for goals won by later axiom-free batches in the control. Do not adopt a reorder that trades a stable axiom-free proof for a stronger assumption; keep baseline preference if the comparison does not justify changing it.
* Predicates need no routing; `inverts` that are all `Prop`-sorted leave the
  order unchanged.

### S0.4 Replay diagnostic and tests

The note requires replays from *fixed cores* (§10.2 "Replays"). A prover run
cannot pin a core, so add a prover-free diagnostic:

* New tactic `hammer_replay "<format>" "<file>"` (`g_hammer.mlg`,
  `hammer_main.ml`). `<format>` is `vampire`, `eprover`, `z3` or `cvc4` and
  selects the matching `Provers.extract_*_data`; hand-written cores use
  `cvc4`, which is one axiom name per line with `%` comment lines. The
  tactic then calls `reconstruct` on the current, already introduced goal.
  Include a real status line even in synthetic fixtures, so S1 can share its
  status gate. Export the tactic in `hammer_main.mli`. It closes the goal
  or fails, so `Qed` and `Print Assumptions` work on the result.
* `tests/plugin/spec_defs.v`: the probe definitions of review 2, Appendix A,
  as compiling definitions, not the review's module path `Defs`. Use the
  explicit return motive of `extraction_indexed.v:vhead` for `vhd`; for
  `vtl` return `match m with 0 => unit | S k => vec A k end` with `tt`
  and the tail as branches. Compile the declarations and all Appendix A
  goal statements before collecting cores; qualify constructors or use `@`
  as required by the declarations' actual implicit arguments.
  Check in self-contained files; capture baseline output against these
  declarations on the unmodified translation, with explicit `intros` names
  matching the core. Record goal, format, prover/version, options, premise
  slice and revision beside each capture; label synthetic cores separately.
* `tests/plugin/spec_replay.v` with cores under `tests/plugin/cores/`:
  1. `packet` (g01) with default `ClearUnused`, from the baseline core and
     from the core containing only `$_typeof_h` and the conjecture. Both must
     close. Explicitly `intros n h` and use the qualified family name in
     the baseline capture. Do not sneak an inverse into the typing-only
     core or disable clearing to make the reduced fixture pass.
  2. A goal with one inverted hypothesis and one unrelated local: the
     unrelated local is still cleared and the proof closes. Exercise the real `Tactics.clear` path with `ClearUnused` on: in the reconstruction branch immediately after clearing, assert named-context membership, not just a proposed `clear …` message. Include separate single-leaf fixtures with a bare Unicode-initial hypothesis and `$_def_<local>` for a local definition: neither owner occurs in the goal; require the named owner (and the definition's otherwise unused body dependency) present and an unrelated disposable local absent. Include a qualified-global-only negative with the same local basename.
  3. `fin 0 → False` (g05) and `appf k → ∃n m. k = f n m` (g07).
  4. A `vec` goal (g03) closes. Record winning tactic, batch and assumptions in each routing arm; no particular batch number is an acceptance criterion.
  5. A goal closable by the first batch: `Print Assumptions` shows no
     `eq_rect_eq`.
  6. Separate cores naming `$_inversion_<ind>$1` (hint only; pair with
     `$_typeof_h` for the owner) and `$_hinv_h$<ind>$e` (hint plus both
     owners); use names synthetic at S0, then recapture on the enabled S4/S5
     translations only for actually emitted rules, keeping the generic baseline as a control. Use `e` absent from the goal and from `h`'s type, so the
     dependency closure cannot mask a lost owner. Assert the exact inversion
     and clear sets including an unrelated disposable local.
  7. A `$_hinv_h$<ind>` core for a goal whose premise slice does not contain
     `<ind>`'s declaration (stage 5, real emitted bundle): the hint is
     recovered and the goal closes; the actual minimized `.p` holds `h`'s
     bundle with the fact and no declaration bundle of `<ind>`.
  Pin the diagnostics with a checked shell recipe, not human inspection:
  delimit each lemma's output, record the winning (not just attempted) batch,
  assert post-clear context, proof closure and assumption controls; propagate `rocq c` and assertion failures. Add
  explicit Make recipes/dependencies on `spec_defs.vo`, the checker and cores
  so parallel and Dune's copied-tree builds work. Prover-free, so add
  `spec_defs.vo` and `spec_replay.vo` to `PLUGIN_VOS`
  **and** `NO_PROVER_VOS` in `tests/plugin/Makefile`; `just check` then
  covers stage 0.
* `tests/plugin/spec_reconstr.v`: g01–g11 and p01–p03 through `hammer` with
  `Set Hammer SAutoLimit 0`. Needs provers: `PLUGIN_VOS` and
  `EXTRACTION_VOS` only. Expected after this stage: all eleven data-family
  goals and the three `ev` goals close. Record the batch each one closed in
  as a comment; a goal that still fails here is a finding, not something to
  comment out.
* Update `tests/plugin/EXPECTED-extraction.md` with the new enforced goals.

Acceptance: `just check` green; `make tests-plugin` green; the three clearing
failures (g01, g05, g07) and the six routing goals pass in `spec_reconstr.v`.

### S0.5 Directed inversion from a named owner (experimental, outside Stage 0 acceptance; `hammer_main.ml`, `run_tactics`)

A core that names `$_hinv_<h>$<ind>` says which hypothesis the ATP inverted. So
does `$_typeof_<h>` (or the bare proof hypothesis `h`) next to
`$_inversion_<ind>[$n]` when `h`'s type is in `<ind>`. S0.1–S0.2 use that only
to keep `h` and to add the `inv:` hint, so the tactics must rediscover which
hypothesis to invert.

* Experimental arm: one extra batch, placed second (after the unchanged first
  batch, before the `dep: on` batch of S0.3 when that is also moved). Its
  tactics are those of the first batch, each prefixed by the directed step on
  every such `h`, in context order: `sinvert h`, or `sdepinvert h` when
  `<ind>` is an indexed data family in the sense of S0.3
  (`theories/Tactics/Tactics.v:759–760`). The batch tactic must close every
  resulting subgoal. For an empty fiber the directed step alone closes the goal.
* Cap the number of directed hypotheses at three per attempt; with more, skip
  the batch. The reported tactic includes the prefix and must replay in a
  fresh proof.
* Control: the current order with identical owner fixes, cores and limits.
  Compare closures, elapsed time and `Print Assumptions`. Adopt under the
  criterion of S0.3: no stable axiom-free proof may be traded for one with a
  stronger assumption. `sdepinvert` can depend on `eq_rect_eq`/`JMeq_eq`;
  record it.
* Tests in `spec_replay.v`: the `fin 0` core (g05) closes in this batch by the
  directed step alone; a `vec` core (g03) records its winning batch and
  assumptions in both arms; a core naming no owner leaves the batch list
  unchanged.

---

## 4. Stage 1 — Prover status (§10.3)

### S1.1 Recognize `ContradictoryAxioms`

* `Atp_names`: `type szs_status = Theorem | ContradictoryAxioms` and
  `szs_success_of_line : string -> szs_status option` (matches
  `SZS status Theorem` / `SZS status ContradictoryAxioms` after any `#`/`%`
  prefix). Unit-tested in `test_atp_names.ml` with real lines from all four
  provers, plus `Timeout`, `GaveUp` and `CounterSatisfiable` as negatives.
* `Provers.invoke_prover` (`:196`): replace the `grep -q "SZS status
  Theorem"` shell-out (`:204`) by reading the output file through that
  function; return `szs_status option`. Thread it through `call_*` and
  `call_prover`, and store it in a new `atp_info.status` field.
* One file reader/gate for live invocation, `hammer_hook_tac` replay
  (`hammer_main.ml:1385`) and `hammer_replay`; scan exact status tokens, not
  substrings, keep command-error handling. Pass the accepted status into
  `extract_*_data`/`get_atp_info` (update `.mli` and dispatch tables); never
  synthesize `Theorem` for a replay. Keep prover, status and core together
  across parallel selection, minimization (including fallback) and retries.
* For artifact-backed evaluation/debugging, bind the attempt key and prover/format
  at invocation to the exact submitted `.p`, its provenance sidecar and the
  resulting output consumed by the parser. Archive their bytes and hashes
  before temp cleanup. An accepted minimization step replaces the whole record
  with the reduced problem's record; no improvement, timeout or failure returns
  the last accepted record intact. Test both paths with distinct original and
  reduced inputs. Retain contradictory attempts even if a later attempt wins.
* Fixed-output replay can test reconstruction from hints alone, including
  synthetic fixtures; `Qed` authenticates the Rocq proof, not the ATP run.
  For attribution, verify the recorded hashes, not filenames or core names.
  Swap outputs or sidecars between two inputs sharing leaf names: even if the
  hints reconstruct, require unknown provenance, not an attributed hit.
* Both **plugin** output filters already pass the status line
  (`call_vampire` `:311`, `call_eprover` `:222`). Preserve their proof
  records: a conjecture-free refutation lists no conjecture. In contrast
  `eval/atp/Makefile:o/eprover/%` still keeps only `# SZS`; keep `% SZS`
  there too. Exercise the actual eval make rule with a stub E emitting a
  `file(...)` record plus `% SZS status ContradictoryAxioms`; assert both
  survive in the saved output (retain the old `#` case as a control).
* Do not infer global inconsistency from empty `deps`/`owners`: generated
  definition, case, lift and other auxiliary axioms can come from a local
  declaration or the conjecture's bundle. For evaluation retain the decoded
  input names before categorization and write a per-problem sidecar at dump
  time mapping emitted names to contributing bundles (goal, individual
  hypothesis, global/background; union for shared axioms). Do not change
  the prover input. Classify a complete core with local/goal provenance as
  context-dependent (not proof that the locals were necessary), exclusively global/background as a reported global-only alarm;
  empty names, missing/mismatched sidecar, unreadable/incomplete core or
  unclassified origin is unknown, not a hit. Bind the sidecar to the input
  hash, retain it through artifact staging (not a prover input), and supply
  provenance with the debug diagnostic too. Persist verdict plus problem/core
  identifiers for the summarizers independently of debug logs and reconstruction
  success. For each global-only hit retain a reproducer with just the cited
  global axioms and `$false` as conjecture, no goal/hypothesis bundles. Without
  a proof checker, independently rerun that sliced problem and archive bytes,
  commands and raw statuses. If the core is unavailable/incomplete but the
  input and sidecar match, try the full exclusively global/background slice
  with `$false` as a separate diagnostic; do not upgrade the original unknown
  attribution. A repeated solver verdict is a reproducible alarm, not a
  verified refutation; timeout or failure to reproduce is inconclusive.

### S1.2 Evaluation scripts

* Admit `ContradictoryAxioms` alongside `Theorem` in both confirmation
  candidate selection (`eval/run-confirmation-grid.sh`) and its verifier
  (`eval/tools/summarize-confirmation.py`: `RECONSTRUCTABLE_RE` and counts).
  `Unsatisfiable` stays an ATP success where previously counted, **not** a
  new replay candidate. Invalidate stale selection/replay checkpoints.
* Also update `summarize-screening.py`, `summarize-premise-screening.py`
  (`ATP_SUCCESS`), `stat.ml` and `run-dry-sample.sh`. Preserve distinct raw
  statuses, totals and per-status counts; no blanket conversion to Theorem.
  Report normal-run global-only hits (S1.1) separately from false-conjecture
  consistency runs. Status by itself says nothing about premise provenance.
* Curated consistency lists. The check keeps the goal's hypotheses and
  rewrites the conjecture to `$false`, so a lemma with a hypothesis in an
  empty fiber must not be on the list. Curation can flag a refutation, not
  establish why it happened. The lists in `eval/corpora/*/consistency-lemmas.txt` were
  curated with the old translation, though, and the negated-atom rules make
  more contexts refutable. Run each variant against the entire frozen old list first, recording every lemma's outcome; never select the comparison set using the variant's results. Then run
  `eval/tools/curate-consistency-lemmas.sh` against freshly generated
  problems into a scratch list after stages 4 and 5. Diff against the same
  candidates. Persist a row for every old KEEP (lemma ID, input hash, raw per-prover verdicts, KEEP/VACUOUS/NORESULT), including names of time-limited or missing cases. Review every departure from KEEP. NORESULT is outstanding coverage loss, not permission to remove a canary: keep the old entry and report the gap.
  Require a Rocq justification that the *original local context* entails
  False before excluding any new vacuity; preserve the core and document
  every exclusion. New unexplained alarms block release; never hide one by regenerating the allowlist. Keep the known extensionality reproducer as a separate paired diagnostic on the same selected premises: the omission-off arm must retain its countermodel, and neither arm may reconstruct the false Rocq goal. Its known omission-on alarm is neither a win nor by itself a blocker. This exception does not excuse another canary because extensionality happens to be imported.

### S1.3 Tests

* Unit tests as above. Deterministically drive the **live** command/filter/
  status/extract/reconstruct path with PATH-local fake Vampire and E emitting
  the captured proofs; test each alone, disable reconstruction retries for this isolated test and
  pretactics, and assert the accepted status and named core before `Qed`. A Timeout
  substitute with identical proof lines must fail. Drive the evaluation gate
  and summary tools on a tiny artifact tree: Theorem and ContradictoryAxioms
  selected exactly once, Unsatisfiable counted only where applicable,
  Timeout neither. Run the actual eval replay on the staged candidates (not a fabricated success marker); require at least one `ContradictoryAxioms` candidate reconstructed and counted, separately from ATP success and eligibility counts. Repeat the negative with `GaveUp` and the identical core. Include local-typing, local-definition (`$_def_<local>`), local auxiliary, global-only and
  unknown-provenance contradictory cores; check the hit counts separately
  from curated false-conjecture outcomes.
* `spec_replay.v`: canned Vampire-format and E-format `ContradictoryAxioms`
  outputs for `x : fin 0 ⊢ False`, replayed with `hammer_replay "vampire"`
  and `hammer_replay "eprover"`, so both proof parsers are exercised on a
  conjecture-free refutation.
* `spec_reconstr.v`: `x : fin 0 ⊢ False` with only Vampire enabled. Require reconstruction, not a particular live status:
  Vampire may find either proof depending on which strategy finishes first.
  The fixed-output and fake-prover tests above pin status handling.

---

## 5. Stage D — CVC4 time limit (§10.7)

* **S-D.1.** `call_cvc4` (`provers.ml:354`): pass `--tlimit` in
  milliseconds, as `eval/atp/Makefile:39` already does. CVC4 1.8 does not
  enforce the flag reliably, so `htimeout` remains the real limit; say so in
  `eval/README.md`. Regression: drive the plugin's actual `call_cvc4`
  with a PATH-local argv-recording `cvc4` behind `htimeout` (or an argv-
  recording forwarding wrapper). Set ATPLimit to 3 seconds; assert CVC4
  receives `--tlimit 3000` and `--dump-unsat-cores-full` with the problem
  path, while `htimeout` receives **4 seconds**. Return a canned valid
  core/status, enable only CVC4, disable the `sauto` shortcut, and require
  the argv record to exist. Run as a prover-free plugin command test in
  `NO_PROVER_VOS`; timing a live CVC4
  or checking `eval/atp/Makefile` alone cannot detect the plugin regression.
