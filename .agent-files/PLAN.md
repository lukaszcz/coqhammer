# Implementation plan: specification extraction for dependent inductive types

Design: `$PROJ_DIR/notes/spec_extraction.md` (revision of 2026-11-20), with
`notes/reviews/spec-extraction-adversarial-review.md` and `…-review-2.md`
(probe definitions and hand-written rules are in Appendix A/B of the second).
`§N` below always refers to a section of the design note.

Code base: branch `spec-extraction` at `ba29cd0`. Against the note's `27b80e8`
the only source change is `provers.ml` (#239, the E status filter), so the
note's line references still hold. Line numbers below were re-read at
`ba29cd0`.

This plan describes work relative to that revision, not verified results of a future implementation. The note’s probe counts are historical comparisons, not predicted pass counts.

---

## 1. What reading the code adds to the note

These points change how a stage is built, or are not in the note at all.
§12 records policy choices; the stage gates specify the evidence required before enabling a change.

1. **The plugin E filter fix has landed** (`4f298cb`, `tests/plugin/eprover_status.v`), not the equivalent fix in `eval/atp/Makefile`. Verify both paths before the four-prover comparison (S1.1, Stage E).
2. **Hypotheses are never minimized away; inversion families are.**
   `prepare_atp` passes every hypothesis (`provers.ml:460`,
   `depnames = hyps @ deps1`) and `get_atp_deps` filters a map built from the
   global definitions only (`:184`). So "add the owners of `$_hinv_` axioms to
   `get_atp_deps`" (§10.2) is a no-op. The real gap is the family:
   `Provers.get_types` maps `$_inversion_<ind>` to the *target of the
   inductive's arity*, which is a sort, hence `$none` (`:127`, `:141–145`). A
   core that uses only `$_inversion_I` and `$_typeof_h` minimizes to a problem
   without `I`'s bundle. Fix in stage 0 by adding `info.inversions` to
   `get_atp_deps`.
3. **Only the result patterns are normalized, not the field types.**
   `destruct_type_eval` (`coq_typing.ml:383`) returns each binder type as a
   delayed *substitution* (`eval_abstr`, `:129`); only the target is evaluated,
   and reifying it normalizes its arguments. The §10.4 fix can therefore leave
   field types exactly as they are today and replace the target alone. The
   note's open remark ("whether field types show the artifact was not
   checked") is answered: they do not.
4. **Not every generic inverse has a membership atom in its antecedent.** For
   a `CEnum` family the subject guard is expanded by `guard_leaf`, so the
   antecedent of `$_inversion_tagged` is `(v = tg(i)) ∧ ⊤`
   (`check-extraction-transl.sh:371–378`), an equation. An equation is not a
   strict atom (`type_guards.md` §3.2), so §9.1 must leave those guards alone.
   Guard dropping applies only when the antecedent is the atomic membership
   of a `CRegular` family or a predicate atom.
5. **`hammer_transl` prints the goal's bundle only** (`hammer_main.ml:1251`
   translates `_HAMMER_GOAL` and nothing else). A local fact lives in the
   hypothesis's bundle, so the shape harness cannot see it. Stage 5 needs a
   diagnostic that prints hypothesis bundles (S5.5).
6. **Translation switches are compile-time constants** in
   `coq_transl_opts.ml`; only `opt_closure_guards` is a `ref`.
   `eval/rebuild-config.sh` builds variants by patching exactly one boolean
   (`opt_dependent_types`). Every new switch follows that convention, and
   `rebuild-config.sh` must learn the new names (S2.4). Consequence: the test
   suite asserts the default configuration only; the non-default side of each
   switch is exercised by `rebuild-config.sh`'s own post-install check and by
   the evaluation.
7. **Status crosses several boundaries:** live invocation, proof filtering, replay eligibility and statistical reporting. S1.1–S1.3 cover the evaluation Makefile and both confirmation and premise-screening consumers as well as the plugin. The consistency side already counts
   `ContradictoryAxioms` (`check-consistency.sh:286`,
   `summarize-screening.py:22`, `grid-engine.sh:1043`).
8. **A cover cache is not needed in v1.** Pattern rules are emitted inside
   `add_inversion_axioms`, whose output `Axhash` already caches per
   declaration (`coq_transl.ml:3507`), and every problem starts from
   `cleanup` (`provers.ml:476`). §9.7's "cache declaration analysis with the
   declaration" is satisfied by construction. If a cache is added later it
   belongs in `clear_declaration_caches` (`coq_transl.ml:102`).
9. **A rule can be written as a `coqterm` and handed to the existing
   pipeline.** `mk_inversion` already builds a `coqterm` formula that
   `prop_to_formula` translates; `convert`'s `Quant` case (`:2145`) produces
   the guard of an informative `∃` binder and the payload conjunct of a
   propositional one, and its `$HasType` case (`:2171`) turns an explicit
   `$HasType(t, A)` node into `make_guard`. Branch construction (§9.4) needs
   no new translation function, only a new `coqterm` builder.
10. Noticed, **not in scope**: batch 7 labels `rhbauto_norew` as
    `"hauto brefl: on drew: off"` (`hammer_main.ml:730`); the tactic is
    `rew: off`. Leave it for a separate fix.

---

## 2. Rules for every stage

* Repository instructions: no TABs; do not edit `CHANGES.md`; no session links
  or agent attribution in commits; do not add steps to `just check`; commit
  when a step is done.
* Verify every commit with `just check`. From stage 2 on the translation
  output changes, so also run `make test-extraction` (needs the provers,
  about two minutes).
* One commit per numbered step (`S0.1`, …) unless stated. Refactors that
  change no output are separate commits from behaviour changes.
* Scope all dependent-translation changes to `opt_dependent_types`. Experimental axiom families have individual switches; correctness fixes to index rendering and the certified root and bounded guard algorithms are compared by revision, not disabled by a fictitious switch. `opt_dependent_types = false`
  must keep producing the pre-dependent-types translation;
  `eval/rebuild-config.sh dependent-types-off` checks that.
* With `Set Hammer ClosureGuards` (`!opt_closure_guards`) or
  `opt_lambda_guards` the inversion axiom takes the fully guarded branches of
  `add_inversion_axioms0` (`coq_transl.ml:999–1014`). Leave those branches
  unchanged; all new work is on the default branch (`:1015–1022`).
* Adding an OCaml file means updating `_CoqProject.plugin` **and**
  `src/plugin/hammer_plugin.mlpack` (dune picks the module up by itself), and
  `tests/unit/Makefile` `MODULES` if it is unit-tested.
* Test-first for every defect: write the fixture, watch it fail, then fix.
* Every new switch lands **on** in this branch as soon as its stage's tests
  pass; `opt_fo_constructor_typing` stays off, being the control. The branch
  is not merged before stage E has run. A switch that regresses the corpus
  is flipped off before the merge; keep its positive shape assertions in the opt-in variant and check the actual default separately.

### Stage map

| Stage | Content | Changes translation output | Depends on |
|---|---|---|---|
| 0 | Reconstruction: owners, clearing, `dep: on` routing | no | – |
| 1 | Accept `ContradictoryAxioms` | no | 0 (for the end-to-end test) |
| D | CVC4 time limit | no | – |
| 2 | Guard-free generic inverse; first-order constructor typing control | yes | – |
| 3a | Index patterns emitted as written (§10.4) | yes | – |
| 3b | Matcher; generic inverse rebuilt at the root | yes | 2, 3a |
| B | Expansion bounds and re-entry (§9.5) | yes (cyclic, over-budget or uncertified expansions) | – |
| 4 | Pattern rules for predicates; census | yes | 3b, B |
| 5 | Pattern rules and local facts for data families | yes | 4, 0 |
| E | Evaluation | – | each switch as it lands |

Land 0 before 1; land 0, 1 and D before recording the stage-2 controls. Archive those controls before 3a, 3b or B changes their translation.

---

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
* New `get_owners : string list -> string list`: decoded `$_typeof_`
  subjects (strip their suffix) ∪ every `hinv_owner` ∪ every `hinv_eqs`
  entry. Separate candidate extraction from local-context lookup.
* `Provers.atp_info` (`provers.ml:7`, `provers.mli`): add
  `owners : string list`; fill it in `get_atp_info` (`:151`).
* `Provers.get_types` (`:127`): strip the `$` suffix on the `$_inversion_`
  branch too, so a pattern-rule name does not raise inside the `try`.
* `Provers.get_atp_deps` (`:184`): add `info.inversions` to the concatenated
  list (finding 1.2). Hypothesis owners need nothing here: the minimized
  writer adds **all** `hyps` to the selected globals. Test the actual rewrite:
  feed fixed info with only a generic inverse and `$_typeof_h` to the same
  selector and writer used by `minimize`; inspect the new `.p` for the
  family's inverse and `h`'s typing, and absence of an unrelated selected
  global. Repeat for an ordinal and a `$_hinv_` name (real emitted bundles
  in stages 4/5). A successful replay or an unsuccessful minimizer falling
  back to the original info would not test this.

Unit tests, `tests/unit/test_atp_names.ml`:

* `get_inversions ["$_inversion_Foo.vec"; "$_inversion_Foo.vec$3"]` =
  `["Foo.vec"]`.
* `get_hinvs ["$_hinv_h$Foo.vec"]` → owner `h`, ind `Foo.vec`, no equalities;
  `"$_hinv_h$Foo.fam$e1$e2"` → equalities `e1; e2`.
* `get_owners` over a mixed list returns `h`, `e1`, `e2` and the
  `$_typeof_` subjects; `get_inversions` over the same list returns the
  family once.
* A primed hypothesis name (`h'`, which arrives already decoded by
  `decode_thm_name`) survives. Include a Unicode-initial owner, malformed
  empty segments and a qualified global typing that must not retain a local.

### S0.2 Clearing (`hammer_main.ml`)

* `get_tac_args` (`:378`): seed `used_ids` (`:404`) with the members of
  `info.owners` that name a hypothesis of the goal. Decide membership against
  the named context of `env` (`Environ.lookup_named`, guarded by
  `Id.is_valid`), **not** through `Nametab.locate`, which a global of the same
  short name would shadow. The existing closure in `hyps_to_clear` (`:432`)
  then applies unchanged.
* Factor the block shared by `hammer_main_tac` (`:1060–1099`) and the
  evaluation replay in `hammer_hook_tac` (`:1397–1413`) into one function

  ```ocaml
  val reconstruct :
    env -> evar_map -> Proofview.Goal.t -> Provers.atp_info ->
    on_success:(clear:Id.t list -> tactic_name:string -> …) ->
    on_failure:(unit -> …) -> on_batch:(int -> unit) -> unit Proofview.tactic
  ```

  so the interactive path, the replay path and the new diagnostic of S0.4
  cannot drift apart. Behaviour-neutral; its own commit.

### S0.3 `dep: on` second (`hammer_main.ml`, `run_tactics` `:466`)

* Name the batches: bind the eighth list (`:732–736`) as `dep_batch`.
* `dep_second` is true when `inverts` contains an indexed data family: an
  inductive with `mind_nrealargs > 0` whose arity sort is neither `Prop` nor
  `SProp`. Read both from `Inductive.lookup_mind_specif` on the global
  environment. The fields are `mind_sort` and `mind_nrealargs` in the
  installed Rocq 9.2
  (`_opam/lib/rocq-runtime/kernel/declarations.mli:197`, `:219`).
* `tactics = first :: dep_batch :: rest` when `dep_second`, else today's
  order (move, do not duplicate, batch eight). The first batch and the
  pretactics are untouched: this preserves preference for an axiom-free proof
  **found by that first batch**, not by arbitrary later batches. The
  legacy `Reconstr` batches stay last.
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
     unrelated local is still cleared (assert on the printed
     `clear …` line) and the proof closes.
  3. `fin 0 → False` (g05) and `appf k → ∃n m. k = f n m` (g07).
  4. A `vec` goal (g03) closes, and the log shows success in batch 2.
  5. A goal closable by the first batch: `Print Assumptions` shows no
     `eq_rect_eq`.
  6. Separate cores naming `$_inversion_<ind>$1` (hint only; pair with
     `$_typeof_h` for the owner) and `$_hinv_h$<ind>$e` (hint plus both
     owners); use names synthetic at S0, then recapture on the enabled S4/S5
     translations, keeping the generic baseline as a control. Use `e` absent from the goal and from `h`'s type, so the
     dependency closure cannot mask a lost owner. Assert the exact inversion
     and clear sets including an unrelated disposable local.
  Pin the diagnostics with a checked shell recipe, not human inspection:
  delimit each lemma's output, assert the winning (not just attempted) batch,
  clear set and assumptions; propagate `rocq c` and assertion failures. Add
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
  context-dependent, exclusively global/background as a consistency hit;
  empty names, missing/mismatched sidecar, unreadable/incomplete core or
  unclassified origin is unknown, not a hit. Bind the sidecar to the input
  hash, retain it through artifact staging (not a prover input), and supply
  provenance with the debug diagnostic too. Persist verdict plus problem/core
  identifiers for the summarizers independently of debug logs and reconstruction
  success. For each global-only hit retain a reproducer with just the cited
  global axioms and `$false` as conjecture, no goal/hypothesis bundles.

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
  every exclusion. A global-only or unexplained refutation blocks release;
  never hide it by regenerating the allowlist.

### S1.3 Tests

* Unit tests as above. Deterministically drive the **live** command/filter/
  status/extract/reconstruct path with PATH-local fake Vampire and E emitting
  the captured proofs; test each alone, disable premise growth retries and
  pretactics, and assert the accepted status and named core before `Qed`. A Timeout
  substitute with identical proof lines must fail. Drive the evaluation gate
  and summary tools on a tiny artifact tree: Theorem and ContradictoryAxioms
  selected exactly once, Unsatisfiable counted only where applicable,
  Timeout neither. Assert that the contradictory case contributes one ATP success, one eligible replay and one reconstructed goal. Repeat the negative with `GaveUp` and the identical core. Include local-typing, local-definition (`$_def_<local>`), local auxiliary, global-only and
  unknown-provenance contradictory cores; check the hit counts separately
  from curated false-conjecture outcomes.
* `spec_replay.v`: canned Vampire-format and E-format `ContradictoryAxioms`
  outputs for `x : fin 0 ⊢ False`, replayed with `hammer_replay "vampire"`
  and `hammer_replay "eprover"`, so both proof parsers are exercised on a
  conjecture-free refutation.
* `spec_reconstr.v`: `x : fin 0 ⊢ False` with only Vampire enabled. Before
  stage 5 Vampire may answer either status (review 2, finding 5), so this
  test pins "either status reconstructs". It becomes a
  `ContradictoryAxioms` test in practice once the negated-atom rule exists;
  the status cannot be asserted deterministically because it depends on
  which strategy finishes first.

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

The other defects of §10 are placed as follows. §10.4 is S3a. §10.5 (two
computations of "informative index position") is closed by S3b.4. §10.8
(type-headed indices) is a scope limit that S4.4 asserts. §10.6 concerns
`notes/gaps.md`, which is outside the repository; it is not part of this
plan.

---

## 6. Stage 2 — Guards (§9.1)

### S2.1 Switches (`coq_transl_opts.ml`)

```ocaml
(* Drop from an elimination rule the parameter and index guards its family
   atom covers (Tier A of notes/type_guards.md). *)
let opt_inversion_guard_omission = true
(* Control for the above: state constructor typing in applied first-order
   form for every constructor. *)
let opt_fo_constructor_typing = false
```

### S2.2 Covered guards

* Lift `classify_leaf` out of `guard_leaf` (`coq_transl.ml:2495`) into a
  top-level `expandable_leaf ctx ty`, so "this guard is the atomic
  membership" has one definition. Behaviour-neutral; its own commit.
* `mk_guards` (`:830`): add `?(skip = [])`, a list of variable names whose
  `$HasType` premise is omitted. A skipped variable is still pushed on the
  context. A propositional variable's premise is never skipped.
* Create `src/plugin/coq_inversion.ml(i)` here, after `coq_erasure` in
  `_CoqProject.plugin` and `hammer_plugin.mlpack`. Its first content is one
  pure function; S3b.2 adds the rest.

  ```ocaml
  val covered_guards :
    cert:spine_certificate -> ctx:coqcontext -> atom:coqterm ->
    (string * coqterm) list -> string list
  ```

  `atom` is the family application `I p̄ t̄`. A variable `x : τ` of the
  list is covered when both hold:
  1. `τ` is a sort, a variable, or a rigid application: a `Const` head whose
     `Defhash` entry is an inductive or stands for itself (axiom, opaque
     constant, constructor), applied to such patterns. A product, a
     `Fix`/`Case`/`Lam` head or a transparent constant is not rigid.
  2. `x` occurs in `atom` at a position reached from the head of `I` through
     argument positions of `I` and of saturated constructor applications
     only. Walk the spine; at a `Var x` argument compare the position's
     formal type, instantiated at the preceding arguments, syntactically
     with `τ`; at a constructor application recurse with that constructor's
     formals (`constructor_formals`, `:76`); anything else ends the path.
     One certified occurrence suffices, but the path must survive translation.
     Check the actual retained spine, not source occurrences: no proof slot,
     carrier projection, collapsed head, partial application or opaque function
     descent counts. Require a typed, saturated family head and a positive
     strict predicate or ordinary membership atom in the emitted antecedent;
     an equation, expanded guard or translated connective is not a certificate.

  Build `spine_certificate` by checking complete telescopes left to right,
  substituting preceding arguments on each edge. For a declaration rule the
  proof must hold for **every** substitution of the quantified variables.
  A conservative v1 accepts a sort, or a saturated inductive/opaque type
  former with known fixed target sort; recursively certify each represented
  argument used on the path. Reject a variable-headed type (including `x:A`
  at formal `A:Set`), a reducible head, a missing declaration, failed sort
  inference or arity mismatch. Certify data membership/constructor heads only
  with a complete classification whose decisions (proof masks, fording and
  carrier/tag choice) do not depend on the instantiation. Sufficient v1:
  reject data declarations with parameter-dependent constructor field types
  or index types; require known fixed sorts also for dependencies on earlier
  indices/fields. Distinguish representation from guard coverage: a closed product such as `nat -> nat` has a fixed informative sort and retained slot, but its higher-order guard fails coverage condition 1. Do not treat `None`/exception falling back to `CRegular`
  or one trial `classify` on formal variables as positive evidence. An
  uncertified edge retains the guard; an uncertified head retains them all.
* `add_inversion_axioms0` default branch (`:1016–1022`): when
  `opt_dependent_types && opt_inversion_guard_omission` and the antecedent is
  certified strict as above, pass `~skip:(covered_guards …)` only for the
  parameter/index binders. Never skip the subject guard that supplies the
  covering atom, including the predicate premise on a proof subject. For `CEnum`, `CSubset`
  and `CEmpty` families nothing is skipped.
* Consequent guards are untouched. The ∃-side rewrite needs the junk-falsity
  condition and is out of scope (§9.1 "What is kept").

Expected output changes (all on `$_inversion_*` lines):

| Family | Today | After |
|---|---|---|
| `fin` (Appendix A, `Set`) | `nat(i) → M(w, fin i) → …` | `M(w, fin i) → …` |
| polymorphic `vec`, `list` | ordinary guards before membership | keep under the conservative field-dependence check |
| `okp`, `isT`, `istrue`, `ev`, `le` | index/parameter guards before the atom | atom only |
| `tagged`, `breflect`, `sumbool` (`CEnum` antecedent) | unchanged | unchanged |
| a family with a function-typed parameter or index | – | that guard stays |

Update the assertions that pin the old shape:
`check-extraction-transl.sh:380–386` (okp), keep `:388–397` (vec outer guards),
`:559–562` (isT), `:575–578` (istrue). Keep the `tagged` and `breflect`
assertions as the "uncovered guard retained" controls.

### S2.3 First-order constructor typing (control)

`add_typing_axiom` (`:3077`): extend the condition of the applied-form branch
to `opt_dependent_types && (has_erasable_content [] ty ||
(opt_fo_constructor_typing && Coq_typing.is_constructor name))`. The branch already conjoins the membership
with the applied unfolding for a product type (`:3093–3099`), which is the
formula §9.1 calls "the control". No new axiom name.

### S2.4 Evaluation plumbing

`eval/rebuild-config.sh`: generalize the `values` dictionary and the `case`
on `$core` to named variants, one per switch (`inversion-guards-kept`,
`fo-constructor-typing`, later `pattern-rules-off`, `local-facts-off`, and
the guarded/guard-free combinations). Extend `--list`, the manifest, the
post-install check (assert one family's `$_inversion_` line has or lacks the
antecedent guard for the omission variant; for the typing control check the
applied `$_typeof_` of a product-typed data constructor with no erasable
content, e.g. `S : nat -> nat`, against the default encoding. Do not use a
predicate constructor or validate this control by inspecting an inverse), `eval/tests/test_rebuild_config.sh` and
`eval/README.md`. Integer bounds (stage B) need the regex to accept integers.

### S2.5 Tests

Add to the shape harness (new `tests/plugin/spec_transl.v` +
`check-spec-transl.sh`, sourced from `transl-assert-lib.sh`; it proves
nothing, so it goes in `NO_PROVER_VOS` as well):

* no antecedent index guard on the **data** fixture `Inductive fin : nat -> Set := F1 : forall n, fin (S n) | FS : forall n, fin n -> fin (S n).` Assert its subject membership remains; separately check predicate atoms (`ev`, `le`);
* negative data control: `Inductive box (A : Type) : Type := wrap : A -> box A.`
  In one dump use `wrap nat 0` and `wrap True I`; the payload can vanish.
  No declaration-level coverage through that slot. Also test a predicate
  indexed by `x:A` at `nat` and `True`: retain the generic guard. No coverage
  through a proof-erased or carrier-collapsed path even with matching source types;
* an uncovered guard retained: a family with a parameter `P : A → Prop`, a
  family whose index occurs only under a defined function in a pattern rule
  (from stage 4), a `CEnum` family;
* consequent guards still present under every `∃`.

Consistency: add to `consistency_canaries.v` / `check-consistency.sh` a dump
whose context holds inhabitants of `vec`, `fin` and a predicate, asserted
unprovable with conjecture `$false`.

`AGENTS.md`, "Tests": with `spec_transl.vo` in `NO_PROVER_VOS`, `just check`
covers the `spec_transl.v` shape assertions. Rewrite the paragraph that says
`just check` covers no translation-shape assertion: the `extraction_*.v` and
`case_prop_transl.v` assertions are still reached only by
`make test-extraction`, which stays mandatory after a change to what
`coq_transl.ml` emits.

Acceptance: `just check`, `make test-extraction`. Probe expectation from the
note: generic inverse alone, 1 → 10 of 24 and 0 → 5 of 12 at 1024 premises;
re-measure, do not assert.

---

## 7. Stage 3 — Index terms (§10.4, §9.7)

### S3a Index patterns as written

* `Coq_typing`: new `destruct_constructor_type : coqterm -> coqterm * coqterm
  list * (string * coqterm) list`. Walk the literal `Prod` telescope with the
  same binder refresh as `destruct_type_eval` (`refresh_varname`,
  `refresh_bvars`, capture-avoiding substitution of the renaming), zeta-reduce
  `Let`, strip `Cast`, and `flatten_app` the target **without evaluating it**.
  If the target's head is not a constant naming an inductive, or the type is
  not a literal telescope, fall back to `destruct_type_app`. Field types come
  out exactly as today (finding 1.3).
* `Coq_erasure.constructor_index_data` (`:153`) calls it. Return one refreshed
  field telescope plus aligned written patterns and a lazy legacy detection
  view. Check lengths before zipping; never classify or match a truncated
  prefix. Consumers that only emit a pattern do not force the detection view.
* `mk_inversion` (`coq_transl.ml:758`) and `mk_prop_inversion` (`:793`) stop
  destructing the constructor themselves and call
  `Coq_erasure.constructor_index_data params params_num cname`; the two
  copies of the parameter substitution (`:762–773`, `:797–808`) go away.
* Leave the other `destruct_type_app` callers alone (`constructor_formals`
  `:81`, `subset_constructor_spine` `:2244`, the three in `coq_erasure.ml`
  that read only field types or the head).
* Separate emission from detection. Keep patterns as written for residuals;
  for legacy fording supply a second, normalized detection view with **the
  same fresh binders** (evaluate copies, not an independent decomposition).
  `ford_indices` tests that view for a bare field; apply each solution to both
  views including earlier residuals. Preserve the old order (normalize the
  declared target before occurrence-parameter substitution); do not WHNF an
  instantiated pattern and thereby solve new fields. Guard classification and case preparation
  must use the identical decision. E.g. `id n` or a beta/zeta redex computing
  to `n` previously forded: assert unchanged solved slot, class and case arity,
  while a stuck `g n m` remains named in emitted equations. Clash/head detection
  likewise reduces copies, never the stored residual. Keep classification
  validation conservative: check that the *written* residual is well-scoped
  after substitution/erasure before emitting it; a dependency hidden by
  reduction in the detection view is not permission to emit a free binder.
  Preserve the special
  equality target (`Equal (_,rhs)`), fallback and binder freshness on both paths.

Fixtures (`spec_defs.v`, asserted in `check-spec-transl.sh`): `app2` and
`fam`/`pfam`. Assert that the index equation of `$_inversion_…fam` mentions
`g` applied to the two fields and that no `$_inversion_` line of these
families contains `$_fix_`; the same for `app2` and `Nat.add`. Exercise the
**data** and predicate inverse emitters separately: require the subject/tag
equation `w = mkfam(x,y)` on `fam`, and no subject/tag on `pfam`. `famo`/`pfamo`
(opaque `go`) are the controls and must not change.

Acceptance: all existing shape assertions unchanged except where a pattern
previously showed a normalized term; `make test-extraction`.

### S3b Matcher and the root rule

#### S3b.1 `src/plugin/coq_index_match.ml(i)` — the matcher

Depends on `Coqterms` only, with the environment passed in, so it can be
unit-tested offline (`tests/unit/Makefile` `MODULES`, after `coqterms`).

```ocaml
type env = {
  whnf : coqterm -> coqterm;
  (* budgeted head normalization; returns its argument when out of fuel *)
  constructor : string -> coqterm list ->
    (string * int * [ `Retained | `Erased_proof | `Unknown ] list) option;
  (* for a certified rigid tag at these arguments: the owning family, number
     of parameters and representation of each slot. A retained payload is
     decomposable only with certified injectivity. Unknown never licenses
     deletion of the corresponding equality. None for a non-constructor, an unavailable
     telescope, a proof-only or carrier-collapsed constructor, or an
     unsaturated application. *)
  equal_by : coqterm -> coqterm -> string option;
  (* an asserted equality of this scope that identifies the two terms *)
}

type outcome =
  | Clash of string list                    (* equality owners used to prune *)
  | Match of {
      solved : (string * coqterm) list;      (* unknown := term *)
      residual : (coqterm * coqterm) list;   (* index-side = pattern-side *)
      used_equalities : string list;
    }

val match_indices :
  env -> unknowns:string list -> (coqterm * coqterm) list -> outcome
(* pairs (rigid side, pattern side), informative index positions only *)

val clashes : env -> coqterm -> coqterm -> bool
```

Rules, applied to each pair left to right under the substitution so far:

1. Syntactically identical: delete.
2. Pattern side is an unsolved informative field, fresh with respect to all
   rigid-side terms: solve it capture-free, and apply the substitution
   to every remaining pair **and** every residual recorded so far.
3. Otherwise head-normalize a *copy* of each side. If both heads are
   constructors accepted by `env.constructor`:
   * compare descriptors on both sides; missing evidence or an uncertain
     slot means retain the whole equation, not treat that slot as proof;
   * different constructors: clash only with certified discrimination at the
     same family and compatible parameters in both represented spines (use
     the same agreement test and record its equality owners as below);
   * the same constructor: parameters must agree, by syntactic equality after
     substitution and head normalization, or by `env.equal_by` (record the
     equality's name). Differing parameters are not injective payloads;
     neither solve nor infer clash from their inequality. If agreement is
     unresolved, or the two payload masks do not agree, keep the *original*
     pair as a residual and do not decompose. Otherwise recurse on the
     informative non-parameter positions; skip proof positions.
4. Anything else: residual, recorded with the terms as they stood before
   step 3's normalization ("terms are emitted as written"). A residual that
   only arises below a reduced head necessarily uses the reduced subterms.
   Supply a separate head-detection query for cover demand: `k = 2 + n`
   still prints `+`, but its certified WHNF may demand a split on `k`.
   Failure to expose a head supplies no demand and never prunes a branch.
5. Accumulate equality owners on both outcomes, including an agreement
   enabling a later nested clash. Return the union across **all** constructor
   trials, even discarded branches and an empty survivor set; local emission
   and replay must retain those premises. Declaration rules have an empty
   equality environment. `clashes` is a verdict-only wrapper solely for
   callers with no local equalities.

Never solve an unknown from a parameter position: injectivity axioms give
nothing for parameters (`add_injection_axioms`, `:3243–3250`).

Unit tests, `tests/unit/test_index_match.ml`, with a hand-written `env`:
identity; bare unknown; `S n` against `S k` (solves `n`); `S n` against `O`
(clash); `S (S n)` against `S k` (residual `k = S n`); a stuck function on
either side (residual as written); `2 + n` against `S k` with an unfolding
`whnf` (decomposes, residual on the reduced subterm); solved-plus-stuck in
one constructor (`n := k` and `f k = j`, with the earlier residual
rewritten); proof positions ignored; the same pair in two scopes of which
only one supplies the parameter equality (one decomposes and reports the
equality, the other keeps the original equation); an unavailable telescope
(no clash, residual); a collapsed constructor head (not rigid); mismatching
parameters alone (no clash); parameter agreement by `e` followed by a payload
clash (`Clash [e]`, including when it prunes the last branch).

#### S3b.2 `src/plugin/coq_inversion.ml(i)` — declaration analysis and branches

The file exists since S2.2. It builds `coqterm` formulas; `coq_transl.ml`
translates them. This step adds:

* `eligible : string -> eligibility option` — the one definition of "a family
  with an emitted inverse" used by stages 3b–5: `opt_dependent_types`; an
  `IndType` in `Defhash` with every constructor present (the condition of
  `add_inversion_axioms`, `:3382`); not `skip_refinement_decl_axioms`; and
  either a predicate under `opt_prop_inversion_axioms` (not `eq`), or a data
  family under `opt_inversion_axioms` with certified ordinary membership.
  For declaration-level transformations require the uniform certificate of
  S2.2, extended to **all** family slots and constructor spines that the new
  branch formulas emit, not just a path used to omit a guard. Fixed proof
  slots erase and fixed data slots survive throughout. A local rule instead
  certifies its actual instantiated telescopes (still uniform in any remaining
  variables). Failed certification declines the transformation, not a branch.
* `match_env ~scope ~equal_by ctx : Coq_index_match.env` built from
  `Coq_erasure.budgeted_whnf`, `Coq_typing.is_constructor`,
  `Coq_erasure.classify` (to refuse collapsed heads) and the
  instantiated telescopes on **both** sides under S2.2 certification (not
  merely `not (check_prop …)`); pass owning family, retained tag, parameter
  count and certified payload mask in the constructor descriptor. Supply
  `equal_by` from asserted in-scope equalities only (none for generic/case).
  Refuse comparison if representation or discriminability is unknown.
* The branch builder of §9.4:

  ```ocaml
  type branch = {
    br_binders : (string * coqterm) list;  (* unsolved fields, telescope order *)
    br_conjuncts : coqterm list;
  }
  val branch :
    subject:coqterm option -> params:coqterm list -> cname:string ->
    args:(string * coqterm) list -> Coq_index_match.outcome -> branch option
  ```

  Collect outcome owners before turning `Clash _` into `None`. Otherwise the conjuncts are, in this order:
  the guard `$HasType(σa, σA)` of every **solved** informative field; the
  residual index equations; and, for a data family, `subject = c(p̄, σ ā)`
  with the full constructor spine — a solved field stays in its slot.
  Unsolved fields, informative and propositional alike, go to `br_binders`
  with types under `σ`; `convert`'s `Quant` case then emits `G(a, A)` for an
  informative binder and the payload `⟨A⟩` for a propositional one
  (finding 1.9), sharing one set of witnesses per branch.
* `disjunction : branch list -> coqterm`: existentially close each branch,
  disjoin, and hoist to the front every conjunct that occurs in all branches
  and mentions no binder of any branch (`Nat(k)` in the `fin (S k)` rule).
  Empty list: `$False`.

#### S3b.3 `rigid_clash` through the matcher

Re-express `rigid_clash` (`coq_transl.ml:927`) as
`Coq_index_match.clashes` in an occurrence environment with no asserted
parameter equality. The case path keeps
the legacy fording policy: it uses the verdict only, and `prepare_case_branch` keeps
fording with `ford_indices`. Do **not** solve constructor-headed patterns on
the case path: a branch equation that leaves `n` universal in
`f(…, vcons(A,n,a,t)) = a` is strictly more general than one specialized to
the scrutinee's index. Regression net: the pruning fixtures (`dnested`,
`dcomputed`, `dcomputed_deep`, `dheight2`, `vhead`). May conservatively prune
fewer branches than the old unchecked rigid-head test; assert the uncertain
branch remains and the certified clashes still prune. Include `C(A,O)` versus `C(B,S k)` with unresolved retained parameters: keep the case branch rather than silently claiming identical case output. Do not change legacy cases with dependent translation disabled.

#### S3b.4 The generic inverse rebuilt at the root

In the default guard mode of `add_inversion_axioms` (`:3380`), only when
precise data inversion is enabled (or for predicates), for an eligible family with at least one
informative index position:

* compute the mask once with `Coq_erasure.informative_index_mask` on the
  declared index formals, in the context of the parameter formals, **after**
  proving slot stability. Even solving a bare field at the root is forbidden
  if the index or emitted constructor spine can change erasure; retain the
  legacy inverse, including its residual, with no new guard omission. This is
  the single implementation §10.5 asks for; `mk_inversion_conjs` (`:730`)
  remains only on the legacy path;
* per constructor, `constructor_index_data` at the formal parameters, then
  `match_indices` with the index formals as the rigid side and the fields as
  unknowns, then `branch`;
* emit `∀ p̄ ī w. [uncovered guards →] atom → disjunction` through a
  generalized emitter (S4.2 adds the negated form):
  `make_fol_forall [] vars (mk_guards ~skip [] guard_vars body)`.

Families that are not eligible, lack a uniform certificate, have no informative
index, or have precise data inversion disabled keep the pre-S3b inverse;
`opt_dependent_types = false` preserves the pre-dependent-types path (including
its evaluated patterns; gate S3a's emitter change as well).

Expected changes: `packet` becomes
`∀ i h. M(h,i) → Nat(i) ∧ ∃x y. Nat(x) ∧ Nat(y) ∧ P(i) ∧ h = pack(i,x,y)`;
`fin` and `ev` keep their constructor-headed index equations, up to
conjunct order. Check `le` branch by branch: a bare field may be solved,
whereas a family parameter is never an unknown. Update the `vec` assertions if the order
moves (under v1 `vec` takes the legacy path).

Screen at the root (§11 stage 3), in `check-spec-transl.sh`:

* solved-plus-stuck: a constructor `∀ n m, … → I n (f n m)`;
* a dependent field guard: `G(y, B(x))` with `x` solved;
* mixed proof/data arities: `packet` keeps `pack(i,x,y)`, never a binary
  `pack(x,y)`, and has no `$Proof` argument;
* an incomplete telescope: a family with one constructor filtered out emits
  no inverse at all (existing `erasure_blacklist.v` pattern);
* mixed instantiation (§10.5): use a genuinely regular data fixture, e.g.
  `Inductive indexed (A : Set) : A -> Set := mk : forall x : A, nat -> nat -> indexed A x.`
  The two unsolved `nat` fields prevent enum/subset collapse. In one dump use
  `indexed nat 0` and `indexed True I`; assert `mk(nat,0,u,v)` versus
  `mk(True,u,v)`, and that the generic root still quantifies `x` and retains
  `i = x` with its guards. No root solve, split, or uniform arity inferred
  from the formal `A`. Add a later field whose type depends on `x` as a
  separate substitution/erasure regression. Run the mixed problem with a
  satisfiable context and `$false` conjecture as well as checking its shape.

Acceptance: `just check`, `make test-extraction`, canaries unchanged.

---

## 8. Stage B — Expansion bounds and re-entry (§9.5)

Required before stage 4. It concerns expansions that exist **today** (the
`CEnum` and `CSubset` guards of `guard_leaf`), which stages 4–5 reach through
payload translation.

* **S-B.1 Reproduce.** Fixtures in `spec_defs.v`:
  use the inhabited `loopE : Set` with `baseE : loopE` and
  `rollE : (exists _ : loopE, True) → loopE`; translate the typing of
  `e := baseE`, not just the declaration. Repeat with two mutual enums with
  base tags and existential payloads over each other. Generate a base enum
  `E0` then singleton-tag enums `tagN : (exists _ : Eprev, True) →
  (exists _ : Eprev, True) → EN`, N=1…6. Both payloads invoke `guard_leaf`;
  two ordinary record fields would classify as `CRegular` and test nothing.
  For a subset use `wrap : nat → (exists _ : Box, True) → Box`. Confirm
  pre-veto classes and nested calls; run the baseline in a time-, output-
  and stack-limited subprocess.
* **S-B.2 Declaration-level decision** (`coq_erasure.ml`). Extend the
  reachability check (`carrier_reaches_inductive`, `:340`) to the paths
  guard expansion actually takes: proof payload types, the domains of
  quantifiers inside them, and nested type arguments, following only
  candidate expansions, including instantiated carriers, normalization and
  generated side axioms. Analyze raw telescopes without recursively calling
  `classify` for the verdict being computed. Mark active family heads even
  across changing parameters; veto the whole cyclic component before caching
  success. Unknown paths or exhausted analysis fuel cannot certify safety.
  In `classify`'s `expand` (`:727`):
  a `CEnum` or `CSubset` candidate whose expansion can reach itself becomes
  `CRegular`. The verdict is then memoized like every other and is a
  function of the declaration and the parameter class, so every slice and
  the minimized problem agree. For a cyclic enum this keeps the constructor
  tags and gives atomic membership, which constructor typing produces and
  the generic inverse consumes. For a subset candidate it means ordinary
  constructors everywhere: applications, partial applications, typing,
  matches and structural axioms.
* **S-B.3 Size budget.** `opt_guard_symbol_budget` (an integer;
  `0` = no limit). Instrument `guard_leaf` to measure, in nodes of the
  translated formula, the largest expansion in the current extraction suite
  (`make test-extraction`) using the hole-weighted template measure below rather than the size of instantiated inputs, and set the initial budget to twice the maximum. It is an
  initial value like the others of §9.5, tuned in stage E.
  Bound expansion, not absolute size of arbitrary input. Certify a template
  over holes for already translated input terms. Count every emitted symbol
  **and every occurrence** of a hole (printed tree, not shared DAG). Compose
  costs by substitution with multiplicities, saturating at B+1 *before*
  materializing copies. Charge siblings, quantifier guards, payloads and
  side axioms against the same root. This bounds output by B × max(1,
  largest input term size); do not treat repeated copies as free. An input
  triggering further translation/expansion is not a hole. Certify costs for
  every instance of the representation class, including actual parameters
  that induce nested expansion; an estimate at formal variables is not a
  certificate. If cost is unknown or exceeds B, choose `CRegular` before
  any application, match or structural axiom, for enums as well as subsets.
  After carrier erasure is chosen, a per-occurrence cutoff must never switch a value back to a boxed
  representation; if `guard_leaf` meets a budget overrun for a `CSubset` at
  an occurrence under this template measure, that contradicts the certificate and fails verification. Raw input size is never an overrun.
* **S-B.4 Run-time guard.** A dynamic stack of families being expanded in
  `guard_leaf` (a `ref` restored with `Fun.protect`). Re-entering a family
  that S-B.2 should have excluded raises the internal error above for a
  subset or enum: atomic fallback must have a coherent typing/inverse path,
  not be chosen at one occurrence. Thread stack and remaining root budget
  through payloads, quantifiers and side-axiom/lift generation, including
  deferred work. Restore on exceptions and discard speculative effects.
* **S-B.5 Bounds as options** (`coq_transl_opts.ml`), with the initial values
  of §9.5: `opt_cover_split_depth = 2`, `opt_cover_max_leaves = 12`,
  `opt_cover_size_factor = 4`, `opt_local_fact_max_survivors = 2`,
  `opt_local_chain_layers = 8`.

Tests: the cyclic enum translated under a small and under the default stack
limit (`ulimit -s` in the Makefile rule), with bounded output of the same
shape; the unsafe subset candidate in one problem containing a construction,
a partial application and a match, all three using its ordinary constructor;
the enum chain reaching a forced cutoff with bounded per-root size and at
most linear total size over declarations. Vary the size of an index copied
into multiple payloads, check multiplicities against emitted tree size, and
check that constructor typing produces the fallback atom and inverse consumes
it. A dynamically reached internal error is a failed test. Existing subset and enum
assertions (`sig`, `sumbool`, `ibounded`, `tagged`) must not move.

---

## 9. Stage 4 — Pattern rules for predicates (§9.2)

Switches: `opt_pattern_rules_prop = true`, `opt_pattern_rules_data = true`
(the second takes effect in stage 5).

### S4.1 The cover (`coq_inversion.ml`)

```ocaml
type node = {
  nd_patterns : coqterm list;            (* one per index position *)
  nd_vars : (string * coqterm) list;     (* node variables with types *)
  nd_depth : int list;                   (* constructor layers per position *)
}
type leaf = { lf_ordinal : int; lf_node : node; lf_branches : branch list }
val cover : string -> leaf list           (* non-root leaves, in BFS order *)
```

* Root: the index formals. At a node, match every constructor against the
  node's patterns at the informative positions; node variables are rigid.
* A survivor demands a split of node variable `k` when one of its residuals
  is `k = d(…)` with `d` a constructor of `k`'s type.
* A variable may be split only if all of these hold: its type is a saturated
  occurrence (`Coq_erasure.saturated_occurrence`) of an inductive with no
  index, all constructors available and classified `CRegular` or `CEnum`;
  the index position it lies under has informativeness independent of the
  parameters as certified by S2.2/S3b.2 (a constant head alone is not a
  certificate); the depth
  along that position is below `opt_cover_split_depth`. A sort-typed
  position never qualifies (§10.8).
* If any index formal ranges over types (after bounded reduction), leave the family generic-only (§10.8), even if it also has a splittable term index. If undecidable, do not specialize.
* Certify uniformity of the **translated spine**, not just the index type's
  head. Require every split constructor's representation, parameter slots
  and retained/erased payload slots to be invariant under all well-typed
  instantiations, including types depending on earlier fields. Check nested
  matches and constructor terms emitted in the rule's payloads as well. A
  constant head such as `list A` does not certify `cons`'s element slot for
  proof versus data `A`. If inconclusive leave the node unsplit or decline
  the rule. Never certify a split from a partial set of children.
* Splitting replaces the node by one child per constructor `d′` of that
  type, with `k := d′(type parameters, fresh informative fields)`; proof
  fields are `mk_proof_cast`s and vanish in translation.
* Breadth-first, always the leftmost demanded variable. Stop at a node when
  nothing is demanded or allowed, and stop the whole construction at
  `opt_cover_max_leaves`, counting pending plus final leaves. If replacing a
  node by all its children would exceed the cap, keep the unsplit node.
* Leaf ordinals are BFS positions, so names are a function of the
  declaration.

### S4.2 Emission (`coq_transl.ml`, `add_inversion_axioms`)

After the generic inverse, for each non-root leaf, in order:

* name `$_inversion_<ind>$<ordinal>`;
* survivors present: `∀ p̄ k̄. [uncovered guards →] I(p̄,π̄) → disjunction`;
* no survivor: `∀ p̄ k̄. [uncovered guards →] ¬I(p̄,π̄)`, written with FOL negation
  (`mk_not`), as the discrimination axioms are. Note that
  `add_inversion_axioms0` drops a `$False` body today (`:996`); the emitter
  must not route this case through that test;
* run S2.2 on the specialized atom for **each** parameter and node variable,
  for both polarities. An erased slot, collapsed constructor or uncertified
  type is not a coverage certificate. Keep uncovered guards outside the
  negation; with omission off keep all guards. Never skip a payload.

Omit a leaf's rule when:

1. it says nothing: one survivor and no conjunct left (`ev(O)`);
2. it can retrigger: a branch contains an atom of `I`, or of a family
   mutually recursive with `I` (reachability through constructor telescopes,
   including binders/guards and proof payloads, not just expandable-guard
   edges), whose index at a split position is not a proper syntactic
   subterm of the leaf's pattern at that position. v1 omits whenever the
   check for a mutual cycle is inconclusive;
3. the running total of emitted rule sizes would exceed
   `opt_cover_size_factor ×` the size of the generic inverse (node count of
   the translated formula).

The generic inverse is always emitted (§9.2 "The generic inverse stays").

### S4.3 Census (§11)

Through `Lift_stats` (`COQHAMMER_LIFT_STATS`), so a default build pays
nothing. Compute the cover for data families too when stats are enabled,
without emitting.

* Keys: `cover.<pred|data>.<inductive>.<measure>`, with measures `leaves`
  (non-root leaves), `survivors` (summed over those leaves),
  `omitted_trivial`, `omitted_retrigger` and `omitted_size`. A family with
  no non-root leaf still writes `leaves=0`, so the denominator is known.
* `Lift_stats.add` accumulates, and one process translates the same
  declaration once per problem. Count each inductive once per process: keep
  the set of counted names in `coq_inversion.ml`, outside the state
  `Coq_transl.cleanup` clears.
* Each process writes its own `lift-stats-*.txt` (`name=count` lines) and
  nothing in `eval/` aggregates them today. Add
  `eval/tools/summarize-cover-census.py DIR`: read every file, keep each
  `cover.*` key once, and print per kind the number of families, the number
  with at least one non-root leaf, and the leaf, survivor and omission
  totals.

### S4.4 Tests (`check-spec-transl.sh`)

* `ev`: `¬ev(S O)` and `∀k. ev(S (S k)) → Nat(k) ∧ ev(k)`; no rule for
  `ev(O)`.
* `le`: `le(n,O) → n = O` and `le(n, S k) → n = S k ∨ (Nat(k) ∧ le(n,k))`.
* A two-index predicate (a small typing judgment `has_type Γ t T` over a
  three-constructor term syntax): split on the term first, then on the type
  only in the leaves where a constructor fixes it.
* No rule for an omitted leaf: a constructor `∀ n, I (S (S n)) → I (S n)`
  (retrigger), plus a mutual retrigger occurring only inside a proof payload;
  a family exceeding the size bound. Compare complete bundles with rules
  disabled: rejected candidates leave no lifts/side axioms or dependencies.
* A predicate indexed by `Type` (`isT`): generic inverse only.
* `pfam` (stuck `g`): generic inverse only, residual over `g`.
* Mixed `list A` payload with proof/data instances: no polymorphic split
  using one instance's arity. For a non-indexed index type with tags `stop` and `fn : (nat -> nat) -> tag`, use a predicate inhabited only at `stop`. At the `fn f` leaf require `G(f,nat -> nat) → ¬I(fn f)` both with omission on and in the fully guarded control. A retained constructor position is not enough to omit a function guard.
* Compare named rules modulo alpha-renaming at 16 and 1024 predictions and
  in the actual `Provers.minimize` retranslation. Drive a successful proof
  with dispensable premises, retain/debug-copy the `.p` written *inside*
  `minimize`, assert the selected set shrank and the family is delivered,
  then compare ordinals and formulas. Fail if no minimized input was captured.
* Canary: a context with `ev 4` and `le 2 5`, conjecture `$false`,
  unprovable.

`spec_reconstr.v`: p01–p03 still close with plain `hauto … inv: ev`.

Acceptance: `just check`, `make test-extraction`. Note's expectation:
guard-free rules reach 11 of 12 `ev` cells; re-measure.

---

## 10. Stage 5 — Data families: pattern rules and local facts (§§9.2–9.3)

Emit both together (§9.3 "Emit both").

### S5.1 Pattern rules for data families

The same cover and emitter with a subject:
`∀ p̄ k̄ w. [uncovered guards →] M(w, I(p̄,π̄)) → disjunction` and
`∀ p̄ k̄ w. [uncovered guards →] ¬M(w, I(p̄,π̄))`. A data family never hits omission rule 1,
because the constructor equation is always a conjunct. Certify the whole rule, including its subject’s constructor equations, under S3b.2 and S4.1. Stability of the split position alone does not establish uniform erasure (§10.5).

### S5.2 Telling the translation which names are hypotheses

`Coq_transl.reinit ?(hyps = [])` stores the names of the goal's local
*assumptions* (not local definitions); `cleanup` clears them.
Derive that set from `Proofview.Goal.hyps`'s `LocalAssum` constructors in
`hammer_main.get_hyps`, before conversion to hhdefs loses provenance. Pass
it separately from the full list of local definitions and assumptions through
initial, growing and minimized `Provers.prepare_atp` calls and diagnostics.
Do not infer it from a name, `opaque`, `$Axiom` or arbitrary `Defhash` entry.
Compute the usable equalities before translating bundles: equality lookup
cannot depend on whether the equality's bundle was translated before `h`.

### S5.3 Local facts (`coq_inversion.ml`, emitted from `add_def_axioms`)

For a hypothesis `h` (data: after `add_typing_axiom`; proof: after the axiom
`h`), when `opt_local_facts`:

* **Admission.** `Coq_erasure.saturated_occurrence` of its type gives
  `(I, p̄, ū)` after bounded head reduction. Exclude type-indexed families
  (a sort-typed index formal: generic inverse only, even for a single
  constructor, common-only fact or recursive layer; §10.8). `I` meets local
  eligibility (S3b.2) and, for a data family, is classified
  `CRegular` *at the actual parameters* `p̄`. Use the mask of this
  hypothesis: `informative_index_mask` on the index formals instantiated at
  `p̄`. Match every constructor (`constructor_index_data p̄ …`) against `ū`
  with `equal_by` answering from the hypotheses of the context whose type is
  an `Equal` (syntactic match of the two terms, either orientation; no
  congruence closure in v1). Admit when at most
  `opt_local_fact_max_survivors` constructors survive **and** the fiber is
  reduced: at least one constructor clashed, or `I` has one constructor.
* **Fact.** `disjunction` of the surviving branches with `h` as the subject
  (no subject and no constructor equation for a proof hypothesis); `$False`
  with no survivor. Closed, so its fields Skolemize to constants.
* **Common conjuncts.** Independently of **both** survivor count and fiber
  reduction, intersect substituted branch conjuncts, including proof
  payloads, for a nonempty survivor set. Keep only nontrivial conjuncts
  mentioning no branch witness (compare modulo alpha-renaming). Emit the
  intersection as one closed fact if nonempty and not already in a full fact.
* **Chains.** With exactly one survivor, a field `u` (informative or
  propositional) whose type is `I p̄ ū′` with every index a subterm of the
  corresponding index of `ū` and at least one a proper subterm is expanded
  in place under the same existentials. Repeat up to
  `opt_local_chain_layers` total layers per root including the first; visit
  fields in telescope order with shared fuel, never fresh fuel per sibling.
  Check descent after substitution, with identical parameters. Reapply
  admission at each child. A terminal admitted multi-survivor disjunction
  consumes one layer and never expands its fields. Keep each field's whole
  membership or predicate atom, including at uncertainty or exhaustion.
  Apply Stage B's root-wide expansion accounting to the combined fact;
  abandon oversize facts without leaking effects.
* **Provenance.** Only in-scope, asserted equality assumptions in `~hyps`
  may justify matching. Accumulate support for **every outcome including
  clashes** reached after equality-assisted decomposition. Union support
  from discarded branches, contributing survivors, common-only facts and
  admitted chain layers. Never reuse equality-dependent results across
  contexts. Name `$_hinv_<h>$<ind>` followed by `$<e>` for each distinct
  support name, sorted. One axiom per hypothesis.
* **Not admitted:** typings under quantifiers; hypotheses of enum, subset or
  empty types; local definitions; global constants.
* **Structural delivery.** When a fact is emitted, record
  `Translation_effects.case_dependency h I` (`coq_transl.ml:352`), the call
  the case path makes at `:1879`. `get_axioms` (`:3515`) then delivers `I`'s
  bundle (typing, injectivity, discrimination, inverse and pattern rules)
  with the hypothesis in every slice and in the minimized problem, and a
  discarded speculation does not leave the dependency behind. Without it a
  fact can mention constructors whose axioms were not selected. Assert in
  `check-spec-transl.sh` that a dump at `Set Hammer Predictions 16`, in
  which the family is not selected, still contains `$_inversion_<ind>` when
  a fact was emitted. Repeat on the captured `Provers.minimize` input
  (S4.4): compare the fact, equality-owner suffixes and delivered bundle.
  Stage E measures the effect.

### S5.4 Reconstruction

Nothing new: S0.1 already reads both name forms. Verify with real cores now
that the axioms exist; replace the hand-written names of `spec_replay.v`
item 6 by cores captured from a prover run, and add a core for a fact that
needed a local equality (both owners survive clearing, an unrelated local is
still cleared).

### S5.5 Diagnostic for hypothesis bundles

New tactic `hammer_transl_ctx`: like `hammer_transl` (`hammer_main.ml:1237`),
but passes `~hyps` and prints the bundle of every hypothesis after the
goal's. A separate tactic, so the existing `hammer_transl` expectations
(`extraction_transl.v`, `lambda_reuse_transl.v`) do not move.

### S5.6 Tests

Shape (`spec_transl.v`, `check-spec-transl.sh`), from §11's list:

* Use a monomorphic vector of naturals and `fin` for the §9.2 shape checks,
  including `Nat(k)` in the consequent and `∀w. ¬M(w, fin O)`. Polymorphic
  `vec A` has a parameter-dependent constructor payload: expect legacy
  inverse only, not a specialized declaration rule. Check both proof- and
  data-element uses in the same problem. Isolate the payload-only failure with `D (A : Type) : nat -> Type`, `dz : D A 0` and `ds : A -> nat -> D A 1`: a fixed `nat` split must not authorize a `ds(A,x,n)` declaration rule when `ds True p n` drops `p`.
* Two inhabitants of one fiber, then sixteen inhabitants of an
  eight-constructor regular family (eight distinct numeral results; two
  unsolved `nat` fields per constructor). Put all inhabitants in the same
  single-survivor fiber. Assert one generic inverse, one closed fact per
  inhabitant, and identical pattern rules independent of inhabitant count.
* A family's axioms identical with and without an unrelated extra premise
  (two dumps, compared modulo fresh binder names).
* Local facts for: a canonical-form goal (`v : vec nat (S n)`); fields read
  in a hypothesis; projections in the goal; a closed depth-2 index
  (`v : vec nat 2`, three layers, ending in `u = vnil(nat)`); a dependent pair;
  an impossible fiber (`x : fin 0`, the fact is `$false`); a stuck residual
  (`h : appf k`, equation over `f`); a hypothesis needing a local equality
  (name carries `$e`); `h : ev (S⁴ n)` (chain `ev(S (S n)) ∧ ev(n)`).
* Controls with no fact: `n : nat`, `l : list A`, a hypothesis of `sig`
  type, a hypothesis under a quantifier.
* Force common-only facts with too many survivors and with no clash;
  include a shared closed payload and witnesses that must not escape.
  No fact for a single-constructor type-indexed hypothesis. Exercise two
  descending siblings with tiny shared fuel, a many-survivor tail, and
  equalities used only in a pruned branch or deeper layer (also all-clash
  `$false`). Remove the equality in a fresh context: no stale pruning or owner.
* Two inhabitants carry different witnesses; one inhabitant's constructor
  equation, index equation and payload share theirs.
* An opaque membership consumer: a lemma quantifying over `vec A n` keeps
  its atomic guard.
* Mixed instantiation (§10.5): a fact at a data occurrence and at a proof
  occurrence of `indexed A` in one dump, each with its own mask.

Canaries (`consistency_canaries.v`, `check-consistency.sh`): each
impossible-fiber fixture paired with a dump whose context holds an
*unrelated* inhabitant (`x : fin 2`) and nothing in an empty fiber, asserted
unprovable; one dump with a chain; one with a local equality.

End to end (`spec_reconstr.v`): all of g01–g11 and p01–p03; g05 and p02 with
only Vampire enabled. Update `EXPECTED-extraction.md`.

Acceptance: `just check`, `make test-extraction`, `just check-extra`. Note's
expectation at 1024 premises: 20 of 24 with rules and facts together, and
the depth-2 `vec` goal on all four provers; re-measure.

---

## 11. Stage E — Evaluation (§11, §9.6)

Run after stage 2 and again after stages 4 and 5; each switch is screened on
its own before the next stage builds on it.

* Before implementing the stages, archive a build of **the actual `ba29cd0` revision** and its installed package/tool versions, selected premises, raw ATP inputs/outputs and reconstructed-goal results. Use the corrected external status reader on the retained raw output for ATP comparison; do not retroactively credit replays the historical plugin did not perform. Keep this historical end-to-end reference separate from the causal controls below.
* Archive three labeled builds from **one stage-2 revision** via
  `eval/rebuild-config.sh`, with
  stages 0, 1 and D common to all three. Keep dependent types on and closure
  and lambda guards at their defaults. B0 (reference) has both S2 switches
  off; F has only `opt_fo_constructor_typing` on; G has only
  `opt_inversion_guard_omission` on. No pattern rules or local facts in any
  of them. B0 is a translation reference, not the merge comparator. Retain
  the actual F and G revisions, manifests and dumps: turning switches off
  after S3 changes the root inverse and does not recreate a stage-2 build.
* Compare each later candidate to **both F and G** and to its same-revision
  parent with just the feature under test off. For an algorithmic change without a switch, use otherwise-identical builds immediately before and after its isolated commit. With first-order typing off,
  test predicate and data rules separately, with guards kept and omitted;
  test local facts alone and with both rules on. Record all switch values
  and integer bounds explicitly rather than relying on branch defaults.
* Freeze a common goal list, selected premise IDs/order, prover binaries,
  options/seeds, time and reconstruction limits, machine and parallelism.
  Validate installed variants with S2.4 dumps and an E-only `hammer` proof
  (initial tactic shortcut disabled; require recognized status and replay)
  before timing. Keep goal IDs, input hashes, raw outputs and replay logs
  alongside each manifest so every delta can be paired and audited.
* Record per configuration: translation time, FOF size, clauses and literals
  after clausification, fresh symbols and their arities, per-prover gains
  and losses, the raw terminal status, and goal IDs reconstructed by any
  prover (union, not sum). Report `Theorem` and `ContradictoryAxioms`
  separately and replay both; an ATP success is not a reconstructed goal.
  Keep ATP-only `Unsatisfiable`, failures, timeouts and missing outputs
  distinct. Report S1.1 core provenance (context-dependent, global-only or
  unknown) separately from curated `$false` hits. Do not infer provenance
  from status. Verify screening, confirmation and
  replay counts against the same canned outputs, including a timeout.
* Report reconstruction separately for goals whose core contains an indexed
  data family: the batch that succeeded and whether the proof uses
  `eq_rect_eq`.
* Use the repeated-occurrence fixtures (two and sixteen inhabitants) to
  separate fixed rule cost from growth per inhabitant.
* Term generation (§9.6): the same recursive problems with and without the
  new rules — an unindexed family, vectors with ground and symbolic lengths,
  and a problem where a pattern rule is present and the generic inverse
  fires anyway. Record timeouts and, where a backend exposes them, term
  depth and instantiation or inference counts.
* Record in every report that CVC4 runs to the outer limit unless S-D.1 is
  shown to change that.
* Before examining results, partition goals by development into tuning and
  held-out confirmation lists. Use the tuning list and S4.3 census to set
  the S-B.3 symbol budget and S-B.5 bounds. Freeze bounds, variants, lists and budgets before running
  confirmation. Do not select new bounds on the confirmation results.
* Corpora already in `eval/corpora/`: `dependent-slice`, `dependent-stdlib`,
  `color-vector`, `equations-examples`, `external-equations`, `stdpp`,
  `stdlib-regression`.

* Structural delivery for local facts (S5.3): compare local facts with and
  without the family's bundle forced in, on the problems where premise
  selection did not pick the family. This needs no switch; diff the two
  builds' dumps for those problems and run the provers on both.

**Merge gate.** Run three paired confirmation rounds for every held-out
configuration, including F and G, rotating run order. Compare the same goal
at the same premise budget: a stable success reconstructs in all three
rounds, a stable failure in none. List both directional differences by goal
and corpus; report intermittent results separately, never as stable gains
or losses. An incomplete round must be rerun, not counted as a failure.

For a mixed result, gains do not cancel stable losses. If either F or G has
a stable success where the candidate stably fails, do not ship that candidate
as default. Use the one-switch ablation to identify the responsible switch
(or combination), disable it and confirm the actual final defaults against
both controls. For a decision-relevant intermittent difference, allow one
additional block of three paired runs. Publish all six outcomes; if the
second block is still mixed, do not enable the candidate. A new
consistency hit blocks merge regardless of gains. Verify the final installed
defaults with `just check`, `make test-extraction` and `just check-extra`;
keep shape coverage for opt-in variants in their post-install checks.

---

## 12. Decisions (settled 2026-11-21)

These six policy decisions were put to the user and answered. Acceptance is conditional on the specified tests and measurements, not on the historical probe results.

| # | Question | Decision | Where |
|---|---|---|---|
| 1 | Defaults of the new switches before the corpus run | On as each stage's tests pass (`opt_fo_constructor_typing` off, as the control); merge only after screening and disabling regressing defaults | §2, S2.1, stage E merge gate |
| 2 | How to replay reconstruction from a fixed core | New diagnostic tactic `hammer_replay "<format>" "<file>"`, sharing `reconstruct` with `hammer` and the evaluation replay | S0.2, S0.4 |
| 3 | How the shape harness sees hypothesis-level axioms | New diagnostic tactic `hammer_transl_ctx`; `hammer_transl` keeps its output | S5.5 |
| 4 | Whether a local fact forces its family's axioms into the problem | Yes, as a structural dependency of the hypothesis, with no switch of its own | S5.3 |
| 5 | Whether minimization keeps the family named by an inversion axiom | Yes: `info.inversions` joins `get_atp_deps`, in stage 0 | S0.1 |
| 6 | Whether to correct `notes/gaps.md` §7 (§10.6) | Not in this plan; the file is outside the repository | §5 |

Choices the plan makes on its own authority, stated here so they are not
mistaken for open questions:

* Two switches for pattern rules (`opt_pattern_rules_prop`,
  `opt_pattern_rules_data`), so stages 4 and 5 can be screened apart.
* The matcher is its own module with an injected environment, so it is
  unit-tested without Rocq.
* The case path keeps fording with `ford_indices` and takes only the
  matcher's clash verdict (S3b.3).
* v1 limits, each conservative and each visible in the census: a node
  variable is split only when its type is an inductive without indices
  (S4.1); a local equality justifies a matching step only by syntactic
  match of an asserted hypothesis (S5.3); a pattern rule is omitted when
  the mutual-recursion check is inconclusive (S4.2).
* Freeze the baseline consistency lists. S1.2 re-curation produces scratch
  diffs; only a Rocq proof of vacuity justifies a new exclusion.
* The operational definition of regression is the paired reconstructed-goal
  comparison against F and G in stage E, not a net ATP success count.

---

## 13. Risks

* **Guard-free rules are not derivable from the guarded ones** (§10.1). Their
  justification is truth in the intended model. The safety net is the
  canaries plus the switch; any new canary that turns provable is a blocker
  for the stage, not a test to relax.
* **Parameter-dependent erasure.** A declaration-level rule fixes one spine;
  an occurrence at a `Prop`-instantiated parameter can have another. Do not
  assume a declaration-level guard or payload fits the occurrence. Check
  pattern rules against their declaration's inverse, and local facts against
  the occurrence's own mask. Without the S2/S3 stability certificate, keep
  the legacy inverse and omit declaration-level refinements.
  The mixed-instantiation fixtures of S3b.4 and S5.6 watch this.
* **Shape churn.** Stages 2 and 3b rewrite `$_inversion_*` lines that
  existing assertions parse by binder position. Update assertions in the
  same commit as the change, and keep `tagged`/`breflect` as unchanged
  controls.
* **`destruct_constructor_type` fallback.** A constructor type that is not a
  literal telescope takes the old evaluating path silently. Log it at debug
  level 2 so the census can count how often that happens.
* **Batch reordering** can introduce `eq_rect_eq` even on a goal previously
  reconstructed without it. Compare assumptions of reconstructed proofs,
  not just success rates. Reordering can change the suggested tactic for a goal
  that batches 2–7 used to close when an indexed data family is among the
  hints. The first batch is untouched; the delay is at most one
  `ReconstrLimit`.
* **Misattributed performance changes.** Later all-off builds are not the
  stage-2 controls. Keep the frozen F/G builds, same-revision ablations and
  held-out paired repeats (§11); a timing fluctuation or a change in status
  parsing must not be counted as a new reconstructed goal.
* **ATP-dependent tests.** `spec_reconstr.v` depends on prover timing like
  the existing `extraction_*.v` goals. Keep each goal to the slice sizes the
  second review found stable, and keep the deterministic claims in
  `spec_replay.v` and the shape harness.

---

## 14. Traceability

| Note | Plan |
|---|---|
| §9.1 covered guards; control | S2.2; S2.3 |
| §9.2 cover, rules, omission, census | S4.1–S4.3, S5.1 |
| §9.3 local facts, chains, ownership | S5.2–S5.3 |
| §9.4 branch construction | S3b.2 |
| §9.5 bounds, re-entry | S-B.1–S-B.5 |
| §9.6 cost, term generation | S4.2 (retrigger), stage E |
| §9.7 matcher, where it runs | S3b.1, S3b.3, S3b.4, S4.1, S5.3 |
| §10.1 soundness levels, canaries | S2.5, S4.4, S5.6 |
| §10.2 names, clearing, routing, replays | S0.1–S0.4, S5.4 |
| §10.3 prover status | S1.1–S1.3; stage E raw-status and replay cross-check |
| §10.4 fresh symbol in index patterns | S3a |
| §10.5 two masks | S3b.4, S4.1, S5.3 |
| §10.6 notes | not in this plan (outside the repository) |
| §10.7 CVC4 limit | S-D.1 |
| §10.8 type-headed indices | S4.1, S4.4, S5.3, S5.6 |
| §11 staging, assertions, evaluation | stage map, S2.5/S4.4/S5.6, stage E frozen controls, paired confirmation and merge gate |

## 15. New and changed files

New: `src/plugin/coq_index_match.ml(i)`, `src/plugin/coq_inversion.ml(i)`,
`tests/unit/test_index_match.ml`, `tests/plugin/spec_defs.v`,
`tests/plugin/spec_transl.v`, `tests/plugin/check-spec-transl.sh`,
`tests/plugin/spec_replay.v`, `tests/plugin/cores/*`,
`tests/plugin/spec_reconstr.v`, `eval/tools/summarize-cover-census.py`.

Changed: `src/plugin/atp_names.ml(i)`, `provers.ml(i)`, `hammer_main.ml(i)`,
`g_hammer.mlg`, `coq_transl.ml(i)`, `coq_transl_opts.ml`, `coq_erasure.ml(i)`,
`coq_typing.ml(i)`, `_CoqProject.plugin`, `hammer_plugin.mlpack`,
`tests/unit/Makefile`, `tests/unit/test_atp_names.ml`,
`tests/plugin/Makefile`, `check-extraction-transl.sh`,
`consistency_canaries.v`, `check-consistency.sh`, `EXPECTED-extraction.md`,
`eval/atp/Makefile`, `eval/tools/curate-consistency-lemmas.sh`,
`eval/rebuild-config.sh`, `eval/tests/test_rebuild_config.sh`,
`eval/run-confirmation-grid.sh`, `eval/run-dry-sample.sh`,
`eval/tools/summarize-screening.py`, `eval/tools/summarize-confirmation.py`,
`eval/tools/summarize-premise-screening.py`, `eval/tools/stat.ml`,
`eval/tests/test_summarize_premise_screening.py` (status fixtures),
`eval/README.md`
(variant manifests, tuning/confirmation protocol and report fields),
`AGENTS.md` (test list only).

Verification artifacts, not source edits: S1.1 provenance sidecars, S1.2
scratch curation lists and exclusion proofs (baseline lists unchanged), and
stage E build manifests, paired run logs, tuning/confirmation lists and
per-goal comparisons.
