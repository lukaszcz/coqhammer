# Extraction test expected profile

This records the current extraction-refactor profile for the extraction TDD
files after suite promotion. All listed items are enforced by `make tests`
(`make -C tests/plugin all`), with `make -C tests/plugin test-extraction` kept as
an alias. Any remaining deviations are called out explicitly below.

## matches

### Enforced now

Passing end-to-end `hammer` goals in `extraction_matches.v`:

- `extraction_myadd_ground`: `myadd 2 2 = 4`
- `extraction_myadd_succ`: `forall n m, myadd (S n) m = S (myadd n m)`
- `extraction_mypred_succ`: `forall n, mypred (S n) = n`
- `extraction_mypred_nonzero`: `forall n, n <> 0 -> S (mypred n) = n`
- `extraction_match_goal`: `forall n (m : nat), (match n with 0 => m | S _ => m end) = m`
- `extraction_k_true`: `k true = 1`
- `extraction_k_cases`: `forall b, k b = 0 \/ k b = 1`
- `extraction_g_deep`: `forall x, g (S (S x)) = x`
- `extraction_g_one`: `g 1 = 1`
- `extraction_is_zero_zero`: `is_zero 0`
- `extraction_is_zero_succ`: `forall n, ~ is_zero (S n)`
- `extraction_hd_d_cons`: `forall (d x : nat) l, hd_d d (cons x l) = x`
- `extraction_even_ss`: `forall n, even (S (S n)) = even n`
- `extraction_tsize_node`: node equation for `tsize`
- `extraction_tmirror_node`: two-step `tmirror` equation on `N l x r`
- `extraction_tmirror_injective`: injectivity via the proved `tmirror_invol` premise
- `extraction_list_map_cons`: stdlib `List.map` cons equation
- `extraction_nat_eqb_refl`: `Nat.eqb 5 5 = true`
- `extraction_rsize_nil`: nested-inductive/nested-fix fallback ground equation
- `extraction_byte_discrim`, `extraction_decimal_discrim`,
  `extraction_three_discrim`: distinct constructors past the first two, with
  `hammer []`

All match/fix goals in this section are unwrapped and enforced in the normal plugin test suite.

## deptypes

### Enforced now

Passing end-to-end `hammer` goals in `extraction_deptypes.v`:

- `no_junk`: `2 + 2 = 4` after the `Program Fixpoint idiv` definition
- `extraction_h_two_specs`: two instantiated `h` specs imply `a = c`
- `extraction_safe_pred_proof_irrel`: `safe_pred (S n)` result independent of proof argument
- `extraction_posnat_payload`: `forall p : posnat, 0 < pval p`
- `extraction_h_proj`: `forall x y z p, proj1_sig (h x y z p) = z`
- `extraction_h_spec`: `forall x y z p, x = proj1_sig (h x y z p)`
- `extraction_safe_pred_spec`: `forall n p, S (proj1_sig (safe_pred n p)) = n`
- `extraction_between_low`: `forall n, n <= proj1_sig (sig_of_sig2 (between n))`
- `extraction_tag_fst`: `forall n, fst (tag n) = n`
- `extraction_refinement_hyp`: `forall s : {u : nat | 0 < u}, 1 <= proj1_sig s`
- `extraction_h_exists`: `forall x y z p, exists u, proj1_sig (h x y z p) = u /\ x = u`
- `extraction_vhead_cons`: vector-head equation on `Vector.cons`
- `extraction_beq_correct`: `forall n m, beq n m = true <-> n = m` using the
  `Nat.eq_dec`/`sumbool`-driven definition and helper lemmas for reconstruction
- `extraction_tr_refl`: transport reflexivity passes end-to-end with `hammer`,
  with the `Hammer_dump` problem `transport-tr-refl.p` still enforced by
  `check-consistency.sh` to pin the ATP-level translation quality independently
- `extraction_idiv_small`: Program `Fix_sub` division small-argument equation,
  using the proved `idiv_small_unfold` reconstruction helper while
  `check-extraction-transl.sh` enforces the premised unfolding axiom
- `extraction_idiv2_small`: bare `Fix lt_wf` division small-argument equation,
  using the proved `idiv2_small_unfold` reconstruction helper while
  `check-extraction-transl.sh` enforces the premised unfolding axiom
- `extraction_idiv3_small`: direct `Fix_F` packaging of the same equation, using
  the proved `idiv3_small_unfold` reconstruction helper while
  `check-extraction-transl.sh` enforces the premised unfolding axiom
- `extraction_dsize_leaf` / `extraction_dsize_node`: split equations of a match
  whose scrutinee is declared at the type-level function `dres dred n`, merely
  convertible to the matched family `dtree n`
- `extraction_dheight_succ`: the same shape with the declared type's arity equal
  to the matched family's telescope, only permuted, so a declared-type reading
  yields a well-formed but wrong index guard instead of an error
- `canary`: `False` with the full file environment and `Set Hammer ATPLimit 5`
  remains wrapped as `Fail hammer` and that failure is enforced by compilation

The bare `Fix`/`Fix_F`, Program `Fix_sub`, and transport/UIP fixtures are
unwrapped and enforced.  The transport ATP dump assertion remains as an
independent translation-quality gate.  The two type-level-function scrutinee
fixtures are additionally dumped as `consistency-dsize.p` and
`consistency-dheight.p` and ATP-checked by `check-consistency.sh`, since a
misread index guard is soundness-relevant rather than merely lossy.

The consistency suite also retains five indexed-family canary groups in the
existing dump names enumerated by `check-consistency.sh`:

- `consistency-prop-or-match.p` / `consistency-false-case-prop.p`: negative and
  positive `reflect` expansions, including the `true` result index;
- `consistency-dsize.p` / `consistency-dheight.p`: vector and `Fin.t 0`
  hypotheses whose constructor indices rigidly clash;
- `consistency-eq-rect.p`: the F*-#1542-shaped equality match under
  `true = false`, together with erased transports across `nat`, `bool`, and
  `string` in one problem;
- `consistency-h.p`: an indexed subset at zero whose carrier payload is the
  refutable proposition `k < 0`;
- `consistency-indexed-poly-subset.p`: a parameter-dependent indexed subset
  whose equal carrier payload is constructed at two distinct indices.

Each group keeps its relevant definition/typing formulas as axioms, so replacing
the conjecture by `$false` checks the emitted theory rather than merely deleting
the exercised shape.

The translation options have canaries of their own: one goal over `ev`,
`vec`, `fin`, `packet` and a wrapper at a `Prop` parameter, dumped at the
defaults (`consistency-options-default.p`), with every option that is off by
default set (`consistency-options-on.p`) and with every option that is on by
default unset (`consistency-options-off.p`); and a goal over types whose guards
nest through their payloads, stated by their membership atoms and definitions,
one of them recursive (`consistency-nested-guards.p`).

### Documented deviations

No dependent-types extraction goals remain wrapped. The `canary`
lemma is intentionally a negative consistency check (`Fail hammer`) and is
enforced by compilation.

## transl

`extraction_transl.v` dumps the problems of its declarations, and
`check-extraction-transl.sh` asks E and Vampire what the axioms state: that a
formula follows from the axioms of a declaration, or that it does not. The form
of the axioms is not checked. The formulas cover:

- the equations of definitions by case expressions, fixpoints, mutual fixpoints
  and well-founded recursion, the last only under their premises;
- refinement types unboxed to their carriers, with their payloads stated by the
  typing or the membership definition;
- matches on indexed families, whose equations do not depend on the index, and
  indexed refinements, which must not equate their indices;
- inversion axioms of indexed families, with the guards they keep;
- `reflect` and `sumbool` guards;
- lambdas shared between declarations and case expressions found in the cache.
