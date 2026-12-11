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
  using the proved `idiv_small_unfold` reconstruction helper while the
  translation-shape gates enforce the premised unfolding axiom
- `extraction_idiv2_small`: bare `Fix lt_wf` division small-argument equation,
  using the proved `idiv2_small_unfold` reconstruction helper while the
  translation-shape gates enforce the premised unfolding axiom
- `extraction_idiv3_small`: direct `Fix_F` packaging of the same equation, using
  the proved `idiv3_small_unfold` reconstruction helper while the translation
  gates enforce the premised unfolding axiom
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
- `consistency-h.p`: an indexed subset at zero whose expanded carrier payload
  is the refutable proposition `k < 0`;
- `consistency-indexed-poly-subset.p`: a parameter-dependent indexed subset
  whose equal carrier payload is constructed at two distinct indices.

Each group keeps its relevant definition/typing formulas as axioms, so replacing
the conjecture by `$false` checks the emitted theory rather than merely deleting
the exercised shape.

Membership bridges have canaries of both kinds in `consistency_canaries.v`,
which sets `Hammer MembershipBridge` (unset by default) for each goal about a
bridge: every canary listed below but `consistency-inverse-bool-index.p` and
`consistency-inverse-singleton.p`, and the applied typing canary that ends the
file. The statement `q_all : forall A (a : A), Q A a` is a hypothesis of each
positive one, so it is in the problem whatever the premises selected, and the
checker requires it, and the bridge of the type concerned, in the problem before
it asks the provers:

- `bridge-bool-true.p`, `bridge-bool-var.p` and `bridge-bool-var-1024.p`:
  `Q bool true` and `b : bool ⊢ Q bool b` from `q_all` at 16 premises, and the
  second at 1024. E or Vampire must prove each of the first two within the
  limit of the other canaries, and Vampire the last within 100 s; E is not
  asked on the last, as it gives up on it without a result. The guard of
  `q_all` at `bool` is the typing atom, which only the bridge of `bool` relates
  to the expanded guard of `b` and to the typing of `true`.
- `bridge-subset.p`: `Q {n : nat | n = 0} (exist _ 0 eq_refl)` from `q_all`
  at 16 premises. Whether E and Vampire prove it is printed on `REPORT:` lines
  and not asserted. The guard of `q_all` at the type `A` is `Type(A)`, and no
  formula of the problem types the lifted predicate of the subset as
  `nat -> Prop`, so `Type(sig nat P)` is not derivable.
- `consistency-empty-codomain.p`: in a section with `A : Type` and
  `f : A -> Empty_set`, a goal whose premises include a lemma about `f`. The
  typing of `f`, through the expanded guard `forall v. A(v) -> $False` of its
  codomain, says that `A` is empty, and the bridge of `Empty_set` adds
  `Empty_set(x) <=> $False`; nothing contradicts either, and with the
  conjecture replaced by `$false` no prover may refute it.
- `consistency-wrap-prop-variable.p`: the goal
  `forall R : Prop, R -> inhabited (wrap R) /\ Wrap nat 0 <> Wrap nat 1` with
  the lemmas `wrap_prop_inhabited` and `wrap_neq`, the latter required in the
  problem. A bridge of `wrap R` at a variable `R : Prop` would say that every
  member of `wrap R` is `Wrap R`, the proof in its field being erased, which at
  `R := nat` contradicts `wrap_neq`; with the conjecture replaced by `$false`
  no prover may refute it.
- `consistency-inverse-bool-index.p`, `consistency-inverse-singleton.p` and
  `consistency-inverse-bridge.p`: goals at `canary_tagged b` (a `bool` index
  and no payload) and `canary_single bool b` (the singleton `A -> Type`),
  whose inverses, required in the problems, have an expanded subject guard,
  next to the three distinct constructors of `canary_t3` or the empty
  `canary_void`; the third has `canary_tagged b` as a term of `Q`, and the
  checker also requires its bridge. An inverse without the guard of the index
  that solves the argument of the constructor derives that guard of every
  object, every object `true` or `false`, or of type `A`, which those types
  refute; with the conjecture replaced by `$false` no prover may refute any
  of the three.

Applied typing has positive canaries at 1024 premises, each dumped with
`Hammer InversionGuardOmission` unset, so that the inverses keep the typing
guards of their parameters and indices. Four are in
`applied_typing_canaries.v`, over the definitions of `applied_typing_defs.v`,
dumped with `Hammer LocalFacts` unset as well: the local facts of `w` and
`u` state the conjectures of `m01`, `m02` and `a01`, which would then be
proved whether or not the applied typing gives the guards. The fifth is
the last goal of `consistency_canaries.v`. The checker requires
in each problem the formulas its proof needs, among them the typing axiom and
the `$applied` axiom of each constant concerned, before it asks the provers:

- `applied-typing-m01.p` and `applied-typing-m02.p`: `w : vec (vec A m) (S n)`
  and `w : vec (list nat) (S n)` each `w = vcons r t` for some `r` and `t`.
  The inverse of `vec` at the parameter `vec A m` or `list nat` has the guard
  `Type(vec A m)` or `Type(list nat)`, which follows from the applied typing of
  `vec` or `list`. E or Vampire must prove each within the limit of the
  other canaries.
- `applied-typing-f01.p`: `u : vec A n, v : vec A m ⊢ vlen (vapp u v) = n + m`,
  with `vlen_spec` required in the problem, which applies to `vapp u v` at the
  index `n + m` through the applied typing of `vapp` and `Nat.add`. E or
  Vampire must prove it within the limit of the other canaries.
- `applied-typing-a01.p`: `u : vec A (S n + m) ⊢ exists x t,
  u = vcons (n + m) x t`, dumped under `Hammer DataPatternRules`, with the
  rule of `vec` at `vec A (S k)` required in the problem; the definition of
  `Nat.add` makes the index `S (n + m)`. E or Vampire must prove it within
  the limit of the other canaries; on the development machine both do in
  under a second, and with the switch unset neither proves it in 30 s.
- `applied-typing-list-bool.p`: `b : bool, l : list bool ⊢ Q (list bool)
  (b :: l)` from the hypothesis `q_all`, with the bridge of `bool` and the
  typing of `bool` required in the problem: the guards `Type(list bool)` and
  `list bool(b :: l)` of `q_all` follow from the applied typing of `list` and
  `cons`. Vampire must prove it within 100 s; E is not asked, as it gives up
  on it without a result at that limit.

The pattern rules of `Hammer PredicatePatternRules` and
`Hammer DataPatternRules` have canaries of both kinds in
`pattern_rule_canaries.v`. With both switches set, one goal over the families
of the file, at 96 predictions, so that the premises hold the declaration of
every family and of its index types, is dumped with the guards omitted
(`pattern-rules-default.p`), stated (`pattern-rules-guarded.p`, `Hammer
InversionGuardOmission` unset) and closed (`pattern-rules-closure.p`, `Hammer
ClosureGuards` set). The guarded and the closed problems are dumped with
`Hammer MembershipBridge` set: with the guards stated, deriving the rules of
`lb` at `true :: l` and `false :: l` from the generic inverse needs the
typing atoms of `true` and `false` at `bool`, which only the bridge of `bool`
gives; the problem with the guards omitted is dumped without the bridge, at
the default. The families are `ev`; `vec` and `fin`; `pp`, whose
parameter `h` is a proof; `G` and `Gd`, whose second index has a type of the
first, `wrapn n`, into which a split of `n` is substituted; `pg` and `dg`,
indexed by `tg`, whose constructor `tg1 : forall n, n > 0 -> nat -> tg` has a
proof field; `lv2`, with a leaf at depth 2, `x :: y :: l`; `R2`, split at both
of its indices; the mutual block `evn`/`odd`; and `lb`, indexed by
`list bool`. For each problem the checker removes the conjecture and every
pattern rule `$_inversion_<family>$<n>`, checks that the rules and the lines
kept add up to the lines of the problem, and requires the rules of
each family to number as listed: 4 for `G` and `Gd`, 8 for `R2`, 3 for `dg`
and `lv2`, 2 for `ev`, `fin`, `lb`, `odd` and `vec`, 1 for `evn` and `pp`,
and 2 for `pg`, 1 with the guards stated, where the proof of `n > 0` is a
premise and the rule at `tg1 n p O` says nothing. It then poses each rule
as the conjecture of the problem without them: Vampire must prove it within
the limit of the other canaries, or else E. With the guards closed the rules
of `pg` and `dg` are counted and not posed: they state the proof field of
`tg1` by its typing, a `HasType` atom, from which the problem does not derive
the proposition `n > 0` that the typing of `tg1` asks for, and
`check-pattern-rules-pred.sh` and `check-pattern-rules-data.sh` pin their
shape. Each problem as dumped, with its rules and the conjecture replaced by
`$false`, is a refutation question that no prover may refute. On the
development machine, over five runs, Vampire derives each of the 102 posed
rules within 3.8 s, 92 of them within 0.5 s. With `CONSISTENCY_JOBS=4` the
derivations take about 18 s and the three refutation questions about 51 s,
and the canaries make `make test-extraction` about 50 s longer.

`check-consistency.sh` compiles the four canary sources in the test
directory and dumps their problems to a temporary directory. The problems of
`applied_typing_canaries.v` need no prover, and the assertions on their text
are also made with no prover, by `check-consistency.sh shapes`, the rule of
`applied_typing_canaries.vo` in `test-no-provers`. `consistency_canaries.v`
requires `extraction_deptypes.vo`, whose compilation runs the ATPs, so the
assertions on its problems are made only with the provers.

A problem whose conjecture is replaced by `$false` is put to the provers as
a refutation question of `atp-lib.sh`. E is given it with every axiom a
hypothesis: its selection of axioms starts from the symbols of the
conjecture and the hypotheses, which `$false` lacks, so that on a problem
of thousands of formulas, as these are, it keeps no axiom and gives up
within 0.4 s. A problem that no prover may prove, a refutation question or
a false conjecture of its own, must be searched by at least one installed
prover: E giving up in under half its limit, or a prover killed or crashed
without an answer, did not search it and checks nothing, and the test fails
when no prover searched the problem. A prover that is not installed is
skipped. With the axiom `~ p(c_24True)`, the negation of the translation
of `True`, added to `consistency-h.p` and `consistency-dsize.p`, E alone
refutes each within 1.3 s; on the problems as dumped, it gives up at the
limit, after about 16 s.

### Documented deviations

No dependent-types extraction goals remain wrapped. The `canary`
lemma is intentionally a negative consistency check (`Fail hammer`) and is
enforced by compilation.

## transl

### Enforced now

`extraction_transl.v` is compiled with output redirected to
`extraction_transl.out`; `check-extraction-transl.sh` enforces line-based
structural assertions that hold with the current translator:

- No `Hammer_transl` lookup failures.
- No untranslated `Init.Logic` connective constants (`and`, `or`, `not`, `iff`,
  `ex`, `all`) in the output. Proof constants such as `eq_refl`/`False_rect` are
  still part of the baseline profile and are pinned where relevant.
- Corpus constants: split-equation checks for variable and compound scrutinees
  (`myadd`, `g`, `k`, `safe_pred`, `pval`, `beq`) plus mutual-fix equations for
  `even`/`odd`, whose successor equations name the other component by its
  constant, with no fresh symbol for it, and which, translated again at the
  end of the output with `Hammer MutualFixpoints` unset, have the two
  equations of the other component under a fresh `$_fix_<id>_` symbol;
  unboxing checks for `h`, `safe_pred`, `pval`, `between`, `tag`,
  and `proj1_sig`; specification checks for inline `sig`/`sig2`/record/prod
  payloads, enum result guards, `Nat.eq_dec` sumbool payloads, and pruned
  Prop-premise arity; shallow-output gates over the covered corpus; premised WF
  equations for Program `idiv`, bare `Fix` `idiv2`, and direct `Fix_F` `idiv3`;
  all three are checked to carry the converted `b <> 0` premise on link and case
  equations, with corpus-wide guards against unpremised WF unfolding equations.
- Forded indexed split equations: `dsize` and `dheight` have unconditional
  equations for both constructors, with no legacy `=> @` index premise and no
  reference to the `dres`/`dswap` type-level functions in their definition
  lines. `dstack_size` likewise has unconditional leaf/node equations even
  though its scrutinee is declared through a type-level fixpoint the
  head-normalizer does not unfold. For nested matching at `dtree 0`, the link
  applies the outer case symbol directly to the inner option case; rigid clash
  pruning keeps the leaf equation and omits the impossible node equation.
- Indexed-family fixtures from `extraction_indexed.v`: declaration inversion
  axioms for `breflect`, `tagged`, `okp`, and `vec` are checked by parsing their
  fresh binders and correlating those exact identifiers across the guard of
  the subject, constructor parameters and payloads, and residual index
  equations. With `Hammer InversionGuardOmission` at its default these
  inverses, and those of `isT` and `istrue`, carry no outer typing guard on a
  parameter or an index but the guard of the index of `tagged`, which solves
  the argument of `tg` in the expanded guard of its subject: each begins with
  the guard of its subject (the family atom; for `tagged` the expansion
  `X = tg(n)`; the premise of a predicate), preceded for `tagged` by the
  `nat` guard of its index, and the typing guards of the other parameters
  and indices, the `Prop` guard of the `breflect` proposition and the
  expanded `bool` guards included, are absent. The output
  ends with the same six inverses translated once more with the option unset,
  in a section of its own after the line `extraction_transl: guarded
  inverses`; there the guarded forms are checked: the typing guards of the
  parameters and indices are present, and where the chain of antecedents is
  pinned they come before the guard of the subject. The field of `tg` is
  the index of `tagged`, which solves it: by default the inverse has no
  witness for it and states its `nat` guard and `X = tg(i)` at the index;
  translated once more with `Hammer InversionSimplification` unset, after
  the line `extraction_transl: unsimplified inverses`, it has its witness
  `n` with `i = n`. `untag`
  fords the constructor's solved index to the occurrence index without a
  premise, so its equation binds that index once; `ibval` erases the
  `IBounded` package to its carrier and expands the `k < n` payload in its type
  axiom, and `ibidx` -- whose body reads the solved index instead of the carrier
  -- equates its result with the scrutinee's index rather than with a fresh
  binder that would occur on the right-hand side alone; `indexed_poly_value`
  likewise fords its constructor index; `fromok`, `fromisT`, `fromtrue`, `cast`,
  and the JMeq match collapse to unconditional equations. Their asserted typing/inversion axioms retain the
  relevant Prop premises and index equalities. In particular, `cast`'s helper
  correlates its exact source/target binders through the equality premise and
  source-payload/target-result typing, and reuses its exact outer function binder
  in both self-typing and the result application. The user `vhead`
  emits only its live `vcons` equation, and `dheight2` emits only its live
  `dbox_succ` equation; neither equation has a legacy index premise. Default
  indexed-subset declaration skipping is pinned by requiring the ordinary
  `$_typeof_extraction_indexed.ibounded` axiom while forbidding
  `$_inj_extraction_indexed.IBounded` and `$_inversion_extraction_indexed.ibounded`.
  The typing axiom is the membership of `ibounded` in `nat -> Type`, the same
  translated again at the end of the output with `Hammer AppliedTyping`
  unset, and the applied typing axiom
  `$_typeof_extraction_indexed.ibounded$applied` is its applied form
  `forall n. nat(n) -> Type(ibounded n)`, absent with the switch unset.
  The typing axioms of the constants whose types have erasable content are
  the membership and the applied typing axiom, which holds the expanded
  guards the assertions above pin. The typing axioms of every constant whose
  `$applied` axiom is asserted on are translated again at the end of the
  output with the switch unset and every other option at its default: for
  each of them but `ibounded`, whose type has no erasable content, the typing
  axiom is the conjunction of the two default ones, the membership first, and
  no `$applied` axiom is emitted.
  `ibpart`, an under-applied `IBounded`, is eta-expanded and collapsed to the
  lambda `f x = x`, and its typing axiom instantiates the `k < n` payload at the
  literal occurrence index on both sides of the implication -- the index formal
  the classification substitutes for the forded argument is free here, so
  leaving it in the residual field types aborted the translation.
- Indexed guard expansion: `introT` and `$_typeof_Nat.eqb_spec` each contain
  `ReflectT` and `ReflectF` alternatives with the positive/negative proposition
  payload and `= true`/`= false` residual index equations. For `Nat.eqb_spec`,
  the exact generated proposition helpers are checked to define equality and
  both residual equations are checked to name `Nat.eqb` itself. A guard leaf is
  recognized under the same budgeted head normalization as a case scrutinee, so
  the boolean index is not unfolded into a lifted fixpoint copy that no axiom
  relates back to the constant the definition axiom uses; that lifted copy is
  forbidden. Their old nominal `$HasType ... reflect` leaves are forbidden.
- Stdlib regression constants: split-equation checks for `Nat.add`, `List.app`,
  and `Streams.hd`; structural checks for `List.Forall`, `eq_rect`, `eq_ind_r`,
  `proj1`, `proj1_sig`, `Acc_rect`, `Nat.eq_dec`, `Nat.eqb_spec`, `sumbool`,
  `introT`, `sig`, `prod`, `Vector.hd`, a `Streams` coinductive destructor, and
  the `Equivalence_Reflexive` typeclass method projection. The generic
  singleton path emits the unconditional `eq_rect(A,x,P,f,y) = f` equation;
  `eq_ind` and `eq_ind_r` contribute only their own translated formulas:
  neither generates a synthetic `$_def_` axiom, so neither carries a
  definitional `$Proof = $Proof` equality. `Acc_rect` carries exactly one
  `Acc` premise. Declaration-level subset injectivity/inversion remains
  present for parameter-dependent `sig`.

### Documented deviations

No disabled translation assertion blocks remain. The transport ATP-dump layer
remains as an independent translation-quality gate in addition to the end-to-end
`hammer` goal. Standard transports now use the generic definition path; no
synthetic transport-definition axiom or definitional `$Proof = $Proof` equality
remains.

## spec_reconstr

### Enforced now

Passing end-to-end `hammer` goals in `spec_reconstr.v`, the fourteen probe
goals of `spec_defs.v`, `p01`-`p03` once more under
`Hammer PredicatePatternRules`, `g02`, `g03`, `g05`, `g08` and `g10` once
more under `Hammer DataPatternRules` and `g05` once more with Vampire alone,
each
with the reconstruction batch and tactic recorded on the development
machine:

Clearing (the hypothesis the inversion acts on is kept as the owner of its
typing axiom although the core names no dependency on it):

- `g01`: `forall n, packet n -> P n` -- batch 1, `hauto inv: packet`
- `g05`: `forall (x : fin 0), False` -- batch 1, `hauto inv: fin`. The axioms
  are refutable without the conjecture: E answers `ContradictoryAxioms`, CVC4
  `Theorem`, and Vampire either, depending on the premises. Either status
  leads to a reconstruction attempt.
- `g05_vampire`: `g05` with Vampire as the only prover -- batch 1,
  `hauto inv: fin`. The run on the slice of 64 premises answers `Theorem`
  first. On the problem of 1024 premises Vampire answers `ContradictoryAxioms`,
  too close to its time limit for a live test; `spec_replay.v` replays that
  answer from a fixed output. Only the reconstruction is required, not a
  particular status.
- `g07`: `forall k (h : appf k), exists n m, k = f n m` -- batch 1,
  `hauto inv: appf`

Routing (`dep: on` reconstruction of an indexed data family):

- `g02`: `forall A (v : vec A 0), v = vnil A` -- batch 8,
  `hauto lq: on dep: on`
- `g03`: `forall A n (v : vec A (S n)), exists x t, v = vcons A n x t` --
  batch 8, `hauto lq: on dep: on`
- `g04`: `forall A n (v : vec A (S n)), v = vcons A n (vhd A n v) (vtl A n v)`
  -- batch 8, `hauto lq: on dep: on`
- `g08`: `forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y` --
  batch 8, `hauto lq: on dep: on`
- `g09`: `forall A n (v w : vec A (S n)), vhd A n v = vhd A n w -> vtl A n v =
  vtl A n w -> v = w` -- batch 8, `hauto lq: on dep: on` or `hauto dep: on`
- `g10`: `forall A (v : vec A 2), exists x y, v = vcons A 1 x (vcons A 0 y
  (vnil A))` -- batch 8, `hauto lq: on dep: on`

Other data families:

- `g06`: `forall k (h : app2 k), exists n m, k = n + m` -- needs no inversion
  (`n := 0`); the reconstruction pretactics, `srun (eauto)`
- `g11`: `forall (p : dpair nat fin), exists a b, p = dp nat fin a b` --
  batch 1, `hauto inv: dpair`

Predicates (inversion of `ev`):

- `p01`: `forall n, ev (S (S n)) -> ev n` -- batch 1, `hauto inv: ev, nat`
- `p02`: `ev 1 -> False` -- batch 1, `hauto inv: ev`
- `p03`: `forall n, ev (S (S (S (S n)))) -> ev n` -- batch 1,
  `hauto inv: ev, nat` or `hauto lq: on inv: ev, nat`

Predicates with the rules of `ev` at its patterns, `~ev(S(O))` and
`ev(S(S(k))) -> Nat(k) & ev(k)`, beside its generic inverse
(`Hammer PredicatePatternRules`, set for these three alone):

- `p01_rules`, `p02_rules`, `p03_rules`: the goals of `p01`-`p03` -- batch 1,
  `hauto inv: ev`. The inversions the core names are reported as
  `spec_defs.ev`, the rules' suffixes stripped.

Data families with the rules of `vec` and `fin` at their patterns,
`X = vnil(A)` at `vec A O`, `Nat(k)` and the spine `vcons` at `vec A (S k)`,
`~HasType(X, fin O)` and `F1` or `FS` at `fin (S k)`, beside their generic
inverses (`Hammer DataPatternRules`, set for these five alone):

- `g02_rules`, `g03_rules`, `g08_rules`, `g10_rules`: the goals of `g02`,
  `g03`, `g08` and `g10` -- batch 8, `hauto lq: on dep: on` or, `g10_rules`,
  `hauto dep: on`
- `g05_rules`: the goal of `g05` -- batch 1, `hauto inv: fin`

On the development machine the core of each cited a rule: CVC4's of `g02`
the rule of `vec` at `O`; CVC4's of `g03` that at `S(k)` beside the generic
inverse; CVC4's of `g05` the rule of `fin` at `O`; CVC4's, Vampire's and E's
of `g08` the rule of `fin` at `S(k)`; and Z3's of `g10` both rules of `vec`.

Each goal is stated after `intros` with explicit names and run with
`Set Hammer SAutoLimit 0`, so it goes to the ATPs and is reconstructed from the
returned core, and with `Hammer LocalFacts` unset: the local facts of the
hypotheses would state the conclusions that the generic inverses, the
rules at patterns and the routing are there to give. The file's own
lemmas are on the search blacklist, so no probe is proved from one proved
before it. The answering prover and the winning tactic within a batch vary
between runs, and no batch number is asserted. Batch 8 is the batch of the
`dep: on` tactics.

`spec_replay.v` also replays E's cores of `p01` and `g08` on problems of 1024
predictions whose inverses carry no outer typing guard, the default of
`Hammer InversionGuardOmission` (`cores/p01-eprover.omission.out`,
`cores/g08-eprover.omission.out`). Both close with `Qed`, `g08` in the batch
of the `dep: on` tactics; on the problems of the same goals with the option
unset E finds no proof within 20 s.

It replays as well cores of E and Vampire captured on problems cut down to
the conjecture, the axioms of the hypotheses and one rule at a pattern or
local fact (`cores/README.md`): the rule of `ev` at `S (S _)` for `p01`
(hint `ev`) and that of `vec` at `S _` for `g03` (hint `vec`), the local
fact of `h : NoDup (x :: y :: l)` (hint `List.NoDup`), the fact of `h : ev
k` through `e : k = S (S m)`, which prints the inversions `ev`, clears `u`
alone and keeps the context `k m e h`, and the fact of `evenish`, a
predicate of `spec_replay.v`, chained through
`e : i = S (S (S (S k)))`. Each replay closes with `Qed`, and so does a
copy of it, stating the same lemma with the same `intros`, whose proof is
the tactic one replay printed; `check-spec-replay.sh` allows no axiom in
`Print Assumptions` for the predicates and at most
`Eqdep.Eq_rect_eq.eq_rect_eq`, by its printed name, for `vec` (`JMeq_eq`
is a theorem proved from it, never listed), and prints the axioms of the
`vec` replay and its copy.
`spec_minimize.v` requires the problem minimized to the core of `p01` to
equal the one minimized to the generic inverse of `ev`, and, at 16
predictions, the premises selected for the goal over `NoDup` to hold the
fact of `h` and the statements of the constructors of `NoDup`, but not the
inductive itself: no `$_inversion_` of it, with or without the suffix of a
rule at a pattern, and no `$_typeof_` of it. The problem minimized to the
fact holds `h` and the fact and no axiom of the declaration of `NoDup`.

### Documented deviations

No probe goal is wrapped in `Fail`: all twenty-three lemmas close.

## guard_omission

### Enforced now

`guard_omission_transl.v` prints the declarations of its fixtures with
`Hammer_transl` in five parts, by default, with `Hammer InversionGuardOmission`
unset, under `Set Hammer ClosureGuards` with the option unset and set, and,
for `packet`, with `Hammer InversionSimplification` unset, and dumps one goal
three times; `check-guard-omission-transl.sh` asserts on the
output and the dumps:

- The inverses of `vec`, `fin`, `ev`, `list`, the polymorphic predicate
  `holds` (a parameter of product type and an index at its type variable),
  `below` (a proof parameter), `flagged` (a `bool` index), `packet` (an erased
  proof field) and the mixed-arity `List.Add`: by default the chain of
  antecedents under the outer binders is exactly the propositional premises
  and the family atom; with the option unset it is the typing guard of every
  parameter and index (the lifted arrow of a product, the expanded `bool`
  disjunction) followed by the same premises and atom. The consequent is the
  same in both up to fresh identifiers; for `packet` it keeps the proposition
  of the erased field and the guards of the other fields. The field of
  `pack` that is the index of `packet` is solved: the index stands for it in
  its guard, the proposition and the constructor term, it has no witness,
  and no equation of the index is stated. With `Hammer
  InversionSimplification` unset it has its witness, and the proposition,
  the guard and the constructor term are at that witness.
- The inverses of `tagged` (a `bool` index, no payload), `single` (the
  singleton `A -> Type`), `positive` (a `nat` index and a proof payload) and
  `pair_tag` (two `bool` indices), whose subject guard is expanded: by
  default an index that solves a constructor argument of the expansion keeps
  its guard, and every other parameter or index loses it (the parameter `A`
  of `single`; the second index of `pair_tag`, fixed by closed terms). The
  expansion reads the index as typed and the consequent states the guard of
  the argument, so without that guard the inverse would derive it of every
  object. With the option unset every guard is back, and the consequent is
  the same.
- The inverse of `reflects`, whose index is fixed by closed terms only, has
  no outer guard by default. `bounded`, a subset at its declaration, has no
  inverse.
- `$_typeof_vcons`, its lifted product type and the polymorphic lemma
  `vec_poly` keep their `Type` and `nat` guards and are the same with the
  option unset.
- Under `Set Hammer ClosureGuards` the inverses of `vec` and `ev` are the same
  with the option unset and set, every variable guarded where it is bound.
- The problem of a `fin` goal dumped with the option set, unset and set again
  in one process: the conjecture is the same in the three, the two problems
  with the option set agree up to fresh identifiers, and the inverse of `fin`
  with the option unset, under the same name, is the default one with the
  guard of its index inserted after the binders.

## membership_bridge

### Enforced now

`membership_bridge_transl.v` sets `Hammer MembershipBridge`, which is unset
by default, and prints the bundles of its fixtures with `Hammer_transl` with
the switch set (the part `on`), after `Hammer_cleanup`, with the switch unset
and under `Set Hammer ClosureGuards`, and dumps two goals;
`check-membership-bridge-transl.sh` asserts on the output and the dumps. A
bridge is the axiom `$_member_<n>: forall fv x. $HasType(x, T) <=>
G(x, T)`, with `G` the expanded guard at `T`; the shapes are compared up to
fresh identifiers.

- `Q bool true`, `Q {n : nat | n = 0} _` and `Q Empty_set x` each carry
  exactly one bridge, closed: `bool` the disjunction of its constructors, the
  subset the `nat` guard and `x = 0`, `Empty_set` the formula `$False`. The
  subset in `q_zero` is stated with the lifted predicate of its bridge.
- `Q flag true` (with `flag := bool`) and the bundle of `flag` carry no
  bridge: the head of a bridged type is an inductive as written, and the
  unfolding axiom `$_def_flag` of `flag` is the equivalence of its membership
  with the disjunction of the constructors of `bool`, which is pinned.
- `bools0 : list bool` and `bools1 : list bool -> list bool` carry the bridge
  of `bool` under the name of the bridge of `q_bool`. After `Hammer_cleanup`
  the bundle of `bools0` makes it again, and the dumped bundle of `bools1`
  (`bridge-hit.p`) carries that very bridge.
- `guard_only`, where `bool` is only the type of a binder, and `q_wrap_nat`,
  where `wrap nat` is regular, carry no bridge. No bridge is made for a type
  with a variable of its context whose type ends in a sort: `wrap R` with
  `R : Prop`, whose bridge would hold at `wrap nat` through any `R`,
  `{x : A | x = a}` with `A : Type`, `{x : F 0 | True}` with
  `F : nat -> Type` and `{m : nat | p m}` with `p : nat -> Prop`. A variable
  that is a term does not stop it: `{m : nat | m < n}` with `n : nat` has one
  bridge, quantified over `n`, whose formula is pinned, without and under
  ClosureGuards, where `n` is guarded by `nat`. The bridge of `bool` is the
  same under ClosureGuards, and `wrap R` and `{x : A | x = a}` have none.
- `q_self`, a variable of `{b : bool | if b then True else False}`: with
  the switch set the subset type has one bridge; with the switch set and
  unset, the lifted match of its predicate guards the variable it closes over
  by the typing atom, the guard being expanded once on each path.
- The proof `wrapT : wrap True` carries no bridge: `wrap True` is a
  proposition by template polymorphism and its statement is a formula. As the
  type of a variable, in `q_wrap_true`, `wrap True` is an enumeration and has
  one bridge, pinned.
- No bridge is made for a type whose bridge lifts a subterm to a symbol of
  its own at each conversion, in the type term or in the expansion of the
  guard: `{0 = 1} + {0 <> 1}`, whose two propositions are lifted,
  `@sig nat (let k := 0 in fun z => z = k)`, whose predicate holds a `let`,
  `{x : nat | f (0 = 0) = x}` with `f : Prop -> nat`, whose proposition is
  lifted in the expansion only, `tag (match p with conj _ _ => 0 end)` with
  `p : True /\ True`, whose match on a proof is a counted proof case, and
  `tag (0 <: nat)`, whose cast is lifted.
- In every bundle with the switch set, each lifted symbol that the bundle
  defines is mentioned by an axiom other than its definitions, its link
  equations and the bridges.
- With the switch unset, every bundle has no bridge and is the one with the
  switch set without its bridges.
- `bridge-both.p`, the problem of a goal about `bools0` and `bools1`, holds
  both declarations and one bridge of `bool`.
- The problem of `b : bool ⊢ Q bool b` dumped with the switch on, off and on
  again, without and under ClosureGuards: the two problems with the switch
  on are identical, each has one bridge of `bool`, whose dumped formula is
  pinned, and the problem with the switch off has none.

## applied_typing

### Enforced now

`applied_typing_transl.v` prints the bundles of its fixtures with
`Hammer_transl` by default, with `Hammer AppliedTyping` unset, set again, and
under `Set Hammer ClosureGuards` with the switch set and unset, and dumps the
problem of `f : nat -> nat, n : nat ⊢ f (S n) = f (S n)` with the switch on,
off and on again, and under ClosureGuards on and off;
`check-applied-typing-transl.sh` asserts on the output and the dumps. The
shapes are compared up to fresh identifiers.

- A constant whose type is a product with a target that is not a
  proposition has two typing axioms: `$_typeof_<c>`, the membership of `c` in
  its lifted type, the same as with the switch unset, and
  `$_typeof_<c>$applied`, the applied form `forall args. guards ->
  $HasType(c args, R)`. Both are pinned for `S`, `vcons`, `vec`, `list` and
  `Nat.add`, and for `dmk : forall n, ~ P n -> nat -> nat -> dpack n`, whose
  proof field is a premise `~ P n` of the applied form and no argument of the
  application, and for `twice : (nat -> nat) -> nat -> nat`, a plain
  non-recursive definition. With the switch unset each has the membership
  alone.
- `ev : nat -> Prop` has no typing axiom and `P : nat -> Prop` has the
  membership alone: a target that is a proposition gets no applied form.
- `is_zero : nat -> bool` and `lit : light -> Prop`, whose types have
  erasable content, have the membership and the applied form as two axioms,
  pinned, and with the switch unset their conjunction under `$_typeof_<c>`,
  the membership first. The applied form of such a type is emitted whatever
  its target, a proposition included, unless it concludes nothing but its own
  antecedents: a constant whose type has erasable content has an `$applied`
  axiom with the switch set exactly when, unset, its typing axiom has as a
  conjunct an applied form that is not such a tautology. That of `lit`
  expands the enumeration of its argument, `forall l. enum(l) ->
  $HasType(lit l, Prop)`.
- The library constructor `exist`, whose application is erased to its
  carrier: its applied form concludes the guard of the carrier and the
  predicate, two of its premises. It has the membership alone by default and
  with the switch set again, and with the switch unset the conjunction of the
  membership and that applied form, pinned.
- Each bundle has at most one axiom of each of the two names per constant.
  With the switch unset no `$applied` axiom is emitted, and each bundle but
  that of `exist` is the default one with the `$applied` axioms removed, or,
  for a type with erasable content, joined into the membership; set again,
  each bundle is the default one.
- Under ClosureGuards the two typing axioms of `S` are pinned. With the
  switch unset under ClosureGuards, the typing axioms of `S` and `vcons` are
  the membership alone, and the bundles are the ones with the switch set with
  the `$applied` axioms removed or joined as above.
- In the dumped problem, the hypothesis `f` has the membership in
  `nat -> nat` and the applied typing axiom `forall x. nat(x) -> nat(f x)`.
  The two problems with the switch on are identical, and the problem with the
  switch off is the one with the switch on with the `$applied` axioms removed
  or joined, by default and under ClosureGuards.

`arrow_transl.v` and `membership_transl.v` pin the typing axioms of their
functions by default, the membership and the `$applied` axiom, and,
translated again at the end of their output with the switch unset, the
membership alone, or for a function into an enumeration or a subset the
conjunction of the membership and the unfolding, with no `$applied` axiom.

## switches_off

### Enforced now

`switches_off_transl.v` prints the bundles of `list`, `andb` and `S` by
default and with `Hammer InversionGuardOmission`, `Hammer MembershipBridge`,
`Hammer AppliedTyping`, `Hammer MutualFixpoints`, `Hammer IndexTerms` and
`Hammer InversionSimplification` unset together, and, with the six unset
after `Hammer_cleanup`, the bundles of its declarations `dec_all`, whose type
has a `{P x} + {~ P x}` argument, `pick`, `pkt`, whose constructor has a bare
index field, a field whose type depends on it and a payload, and `rpt`,
which repeats its index; `check-switches-off-transl.sh` asserts on the
output:

- The inverse of `list` has the typing guard `$HasType(A, Type)` of its
  parameter with the switches unset, and not by default.
- No bundle has a bridge, by default, where `Hammer MembershipBridge` is
  unset, nor with the switches unset, although `andb` mentions `bool` as a
  term.
- With the switches unset, the typing axiom of `andb`, whose type has
  erasable content, is the conjunction of its two default typing axioms, and
  `S` has its membership alone; neither has an `$applied` axiom.
- The bundles of `dec_all`, `pick`, `pkt` and `rpt` are byte for byte those
  of `switches_off_transl.expected`, fresh identifiers included. The inverses
  of `pkt` and `rpt` keep the witnesses and the index equations of the
  fields that `Hammer InversionSimplification` solves by default.

## inverse_shapes

### Enforced now

`inverse_shapes_transl.v` prints with `Hammer_transl`, by default, with
`Hammer InversionGuardOmission` unset and with `Hammer ClosureGuards` set,
then in the same three settings with `Hammer InversionSimplification` unset,
and by default once more after the switch is set back, the bundles of `bool`,
`True`, `False`, `Empty_set` and of its families `tpred`, a Prop-sorted family
with no parameter and no index whose constructor has fields, `edata` and
`epred`, which have no constructor, `pbox`, at a proposition parameter,
`pparam`, with a proof parameter and a payload, `pindex`, with a proof index,
`rsym`, whose arity ends in the definition `rel A`, `dindex`, a data family
with a proof index, `pfirst`, whose constructor has a payload before an
informative field, the mutual pair `evn` and `odn`, `pchoice`, a Prop-sorted
family with parameters whose constructors have no field, the families of the
simplification below, and `K`, whose index is typed by a let, last in each
part. `check-inverse-shapes-transl.sh` keeps of the output the marker lines
`inverse_shapes: <part> <declaration>` and the `$_inversion_` axioms and
compares them, line by line up to fresh identifiers, with
`inverse_shapes_transl.expected`, which pins:

- A family with no constructor has no inverse: no axiom follows its marker.
- The inverse of a Prop-sorted family with no parameter and no index is
  `$True` under the family.
- Each other family has one inverse, that of the expected file; the
  alternatives of `pchoice` are `$True`. The checker counts the inverses of
  every family in every part.
- In each of the three settings, every family prints axioms of the same
  names, as a multiset up to fresh identifiers, with `Hammer
  InversionSimplification` set and unset: the simplified inverse is never
  supplemented by a second axiom.

By default, `Hammer InversionSimplification` solves in the inverse every
informative field of a constructor that is, bare, an index of the family:
the index formal stands for the field, which has no witness, in the guards,
the payloads and the constructor term, its own guard is stated at the
formal, and the equation of that index is not stated. An equation that the
solution makes an identity is dropped; a remaining alternative with no
equation ends in `$True`. The solved inverse has the name of the
unsimplified one, and it is the only inverse of its family. The checker
asserts on the families:

- `packet`, `pack : forall n, nat -> nat -> P n -> packet n`: no equation of
  the index and no witness of `n`; the consequent has the guard `nat` of the
  index, `P` at the index and `pack` at the index.
- `rep`, `rp : forall n, rep n n`: one solution and one equation, of the
  second index with the first, and no witness.
- `J`, `mkJ : forall n (x : JB (jf n)), JR (jf n) x -> J (jf n) x`: the field
  `x`, solved by the second index, has no witness, and its guard is at that
  index; the equation `i = jf(n)` of the first index keeps its witness `n`.
- `cfam`, `cfc : forall n, T n -> cfam n`, `T` a fixpoint: the guard of the
  second field is `T` at the index, not computed.
- `stepv`, whose indices are stuck terms, and `ev`, `vec` and `fin`, whose
  indices are constructor terms: nothing is solved, and in each of the three
  settings the inverse is the one with the switch unset.
- The consequents of `packet` and `cfam` are the same with `Hammer
  InversionGuardOmission` set and unset, and their outer antecedents differ.
- After the switch is set back each inverse is the default one. With the
  switch unset every inverse is the unsimplified one, which the expected
  file pins in the three parts with the switch unset.
- `pindex`, `rsym` and `dindex` have their bare fields solved by default.

## mutual_fixpoints

### Enforced now

`mutual_fixpoints_transl.v` prints the bundles of the components of its
blocks with `Hammer_transl` with `Hammer MutualFixpoints` set, unset and set
again, dumps the closures of some of them with `Hammer_dump_transl`, and
writes with `hammer_replay_min` the minimized problem of the core
`cores/mutual-odd.out`, which names the successor equation of `odd` alone,
with the switch set and unset, and that of `cores/mutual-par.out`, which
names the definition of `par` and the successor equation of `od3`; it
writes the decision log (`COQHAMMER_STAGE_R_LOG`), and
`check-mutual-fixpoints-transl.sh` asserts on the output, the log and the
problems. Shapes are compared up to fresh identifiers;
the closures compared with the switch unset are each dumped after
`Hammer_cleanup` and compared byte for byte.

- Every component of the blocks `even`/`odd`, `r0`/`r1`/`r2` (each calling
  the next), `tsize`/`fsize` (over the two inductives `tree` and `forest`),
  `pe`/`po` (under a section variable, applied to it), `M.me`/`M.mo` (in a
  module), `le`/`lo` (parameters bound inside the block) and `ie`/`io`
  (primitive integers in the bodies) has the equation
  that calls the other component stated over that component's constant, for
  instance `even(S(x)) = odd(x)`, pinned, and its bundle has no fresh
  `$_fix_` symbol.
- With the switch unset, `even(S(x))` is a fresh symbol `$_fix_<id>_1_odd` at
  `x`, whose two equations are in the bundle of `even`, pinned.
- Set again in the same process, the bundle of `even` is the one of the
  switch set.
- `man`, whose block is written inside one definition, and `col`, whose
  binder `odd` is named like the constant `odd` of another block, keep the
  fresh symbol of the other component, pinned, and their bundles do not
  depend on the switch. So do `pcol`, `fcol` and `jcol`, whose blocks differ
  from those of the constants `od`, `fo` and `jo` named like their second
  binders only at a primitive integer, a primitive float and a primitive
  projection, and `sev`, whose sibling `sod` has the block as its value but
  a type holding a primitive string.
- The block of cofixpoints `zs`/`os` names its components like a block of
  fixpoints, `zs = scons 0 os`, and with the switch unset `zs = scons 0
  $_fix_<id>_1_os` with the equation of the fresh symbol, pinned.
- In the block `fz`/`gz`, `gz` is a proof: `fz` keeps the fresh symbol for
  `gz` and does not name it, and the bundles of both do not depend on the
  switch.
- The closure of `even` holds the equations, the typing axiom and the
  applied typing axiom of `odd`; that of `r0` those of `r1` and `r2`; that of
  `tsize` those of `fsize` and the inverse, the typing axiom, the
  discrimination and the injectivity of `forest`; none of the three holds a
  fresh fixpoint symbol. That of `zs` holds the equation and the typing axiom
  of `os`. With the switch unset, the closure of `even` holds no axiom of
  `odd`.
- The closures of `Nat.add`, which is no block, of `man`, `col`, `pcol`,
  `fcol`, `jcol`, `sev` and of `fz` are the same bytes whatever the switch.
- The minimized problem holds the equations of `odd` and of `even`, and no
  fresh symbol; with the switch unset, those of `odd` and the fresh symbol
  of `even`, and no equation of `even`.
- The decision log has the line `mutual_block<TAB><definition><TAB>
  components=<n><TAB>with=<c><TAB>without=<o>` for each translation of a
  definition whose value is a block of at least two components: the
  components, those that are constants and the others, as the field
  `mutual_blocks` of the census counts them. With the switch set, `even`
  has `components=2 with=2 without=0`, `r0` `components=3 with=3
  without=0` and `man`, whose block is written inside it, `components=2
  with=1 without=1`; with it unset, `oe`, declared like `even`, and
  `oman`, written like `man`, have the same lines. `od3`, which only the
  definition of `par` mentions, has its line from the minimized problem of
  the goal `par 1 = true`, which holds its equation.

## index_terms

### Enforced now

`index_terms_transl.v` prints the bundles of families and constructors whose
result indices are computations, with the switches at their defaults, with
`Hammer MutualFixpoints` unset, with `Hammer IndexTerms` unset, with `Hammer
InversionSimplification` unset as well and alone, and with both set again
in the same process; `check-index-terms-transl.sh` asserts on the
output, up to fresh identifiers. No prover runs.

- The inverse states each index with its constructor heads exposed and its
  stuck terms over the named functions, and the typing of the constructor
  the index as declared: `app2` has `i = add(n,m)`, `app3` `i =
  S(add(n,m))` against `mk3 : app3(add(S(n),m))`, `fam_2` `i = S(S(n))`
  against `add(S(S(O)),n)`, `fam_s` `i = S(mul(n,m))`, `joined` (with a
  parameter) `j = add(m,n)`, `stepv` `i = mul(n,m) & j = S(add(n,m))`
  against the statement `st : stepv(mul(n,m), add(S(n),m))`, `fam_d` `i =
  double(n)`, `fam_l` `i = S(length(nat,l))` against `length(nat,
  cons(nat,x,l))`; none of these bundles holds a fresh `$_fix_` symbol.
- The library family `Desc` of `Stdlib.Relations.Relation_Operators`, whose
  index is `(l ++ [y]) ++ [x]`, the only family of the problems the other
  shape tests dump whose inverse the switch changes, has
  `i = app(A,app(A,l,cons(A,y,nil(A))),cons(A,x,nil(A)))` and no fresh
  `$_fix_` symbol in its bundle.
- `fam_id`, whose index `id n` reduces to the field, is still forded, with
  the field as the index, and the enumeration typing of `mkid` states
  `mkid(n) = mkid(id(nat,n))`. The inverse solves the field by the index:
  it states the `nat` guard of the index and `X = mkid(i)`; with `Hammer
  InversionSimplification` unset it states `i = n` and `X = mkid(n)`.
- An index reduced through the other component of a block names it by its
  constant with `Hammer MutualFixpoints` set: `fam_m` `i = S(f2(n))`,
  `fam_t` `i = S(fsize(f))` (over two inductives), `fam_c` `i =
  S(S(c2(n)))` (two siblings), `fam_q` `i = S(S(qe(c,n)))` (under a
  section variable); with it unset the indices are those written,
  `f1(S(n))`, `tsize(node(k,f))`, `c0(S(S(n)))` and `qe(c,S(S(n)))`.
- The index is the one written when the block has no constant for the other
  component (`fam_cm`, `cman(S(S(n)))`), when the fixpoint is hidden inside
  a definition (`fam_h`, `hid(n)`) and past the exposure limit (`fam_p`,
  `pow(2,9)`, whose bundle and that of `mkp` stay under 4000 bytes).
- A type at an index position is not exposed (`fam_ty`, `i = id(Type,A)`),
  and a proof index, which the translation erases, leaves no equation
  (`fam_pr`). The first index of `fam_pr` reduces to its field, which the
  inverse solves; with `Hammer InversionSimplification` unset it states
  `i = n`.
- `fam_w`, whose constructor-valued index `wr x` has a constructor whose own
  result is `wrap(pow(10,5))`, and whose type index repeats that result,
  translates in under 5 s, as does `mkw`, each bundle under 4000 bytes; so
  do `fam_w2`, `i = wr(x)`, whose index type `W` is that result behind a
  definition, and `mkw2`.
- A let is zeta-reduced and a cast dropped, where an unfolding produces
  them and where the index writes them: `fam_sl` (`sl n := S (let y := n in
  y + y)`) and `fam_sc` (`sc n := S ((n : nat) + n)`) have `i =
  S(add(n,n))`, `fam_ci` (`(S n : nat) + 0`) has `i = S(add(n,O))`, which
  the evaluation with the switch unset reaches over a fresh `$_fix_`
  symbol.  A let chain whose zeta-reduction exceeds 256 nodes is read as
  written: `fam_lw`, which writes it, has `i = add($_let_f(i,n),
  $_let_f(i,n))`, and `fam_lu`, whose definition `lets` holds it, has
  `i = lets(n)`.
- The exposure lifts no form that the index as written does not: `fam_f`,
  whose index `wrapf n` unfolds to `cf (fun x => x + n)`, has `i =
  wrapf(n)` and no `$_lam_`, and `fam_am`, whose index `sw (match n with
  ...)` writes the match, has `i = S($_case_(i,n))`.  Over every bundle
  translated with the switch set, an inverse mentions a symbol of the
  prefixes `$_let_`, `$_cast_`, `$_fix_`, `$_case_`, `$_lam_`, `$_prop_`
  or `$_type_` only for `fam_am` (`$_case_`) and `fam_lw` (`$_let_`).
- With `Hammer IndexTerms` unset the inverses of `app3`, `stepv`, `fam_m`
  and `Desc` hold fresh `$_fix_` symbols, and the index of `fam_ty`
  reduces to its field `A`, which the inverse solves: the guard of the
  field of `mkty` is at the index. With `Hammer InversionSimplification`
  unset as well that inverse states `i = A`. Set again, the bundles of
  `app3`, `stepv`, `fam_ty` and `fam_m` are those of the first part.

`check-index-terms-atp.sh` compiles `index_terms_atp.v`, which dumps three
goals and writes with `hammer_replay_min` the minimized problem of the core
`cores/index-good.out`, which names the constructor statement of `good`
alone:

- The statement of `good : forall k, Good (1 + k)` is at the index as
  written, `add(S(O),k)`, in the dump and in the minimized problem; the
  inverses of `Good` and of `Sum` (`sum : forall n m, Sum (S n + m)`) state
  `i = S(k)` and `i = S(add(n,m))`.
- E and Vampire run for 15 s, and each prove: the goal `Good (1 + k)` from
  the typing of `k`, the statement of `good` and the conjecture; the
  minimized problem; `exists k, n = S k` from `h : Good n` and the inverse
  of `Good`; `exists n m, i = S (n + m)` from `h : Sum i` and the inverse of
  `Sum`. None proves the variant of any of the four whose conjecture is
  `$false`, asked as a refutation question of `atp-lib.sh`, and at least
  one of them searches each variant (see `check-consistency.sh` under
  `deptypes`).

### Documented deviations

The bounds of `fam_w2` hold for an exposure that reads the telescope of
`wr` as declared, but do not show that it does: evaluating the declared
result of `wr` to read its head instead adds about 0.15 s to the 0.13 s
the translation of `fam_w2` takes, far within the bound, and with
`pow(10,6)` in that result the translation takes about 6 s whichever way
the head is read.

A sum stuck on its first argument is read as written: `fam_o`, whose
index is `0 + opq n` over the opaque `opq`, has `i = add(O,opq(n))`, where
the evaluation with the switch unset reads `i = opq(n)`.  The exposure
reduces only at the head, and anything that does not reduce to a
constructor or a variable there is the index as written.

A prover that is not on `PATH` is skipped, and the test fails when neither
is.

## prop_param

### Enforced now

`prop_param_transl.v` dumps goals with a proof in the slot of `vec` typed by
its parameter; `check-prop-param-transl.sh` asserts on the dumps:

- A closed proof is erased from the constructor term (`vcons` with three
  arguments), in `vec` and in the library `cons`.
- A proof named by a hypothesis is kept (`vcons` with four arguments), as is
  the payload at a data instance.
- The inverse of `vec` by default has no guard on its parameter or its index,
  and the one dumped in the same process with the option unset is the default
  one with exactly those two guards inserted after the binders.

## omission_limit

### Enforced now

`check-omission-limits.sh` translates the false goals of
`omission_limit_ext.v` (an index of a sealed type, with functional and
propositional extensionality), `omission_limit_sealed_goal.v` (an index of a
sealed primitive record whose only field the translation erases, over
`omission_limit_sealed.v`) and `omission_limit_poly.v` (the same at a
polymorphic predicate) with `Hammer InversionGuardOmission` unset and set.
These are the documented limits of the omission, not regressions: the
inverse without its outer typing guards is not implied by the guarded one,
and with the option set the axioms of each of these problems alone are
contradictory, so that an ATP proves any goal whose premises include these
declarations, whatever it states, and only the reconstruction in Rocq rejects
it.

- The two problems of each fixture differ, and only in their `$_inversion_`
  axioms up to fresh identifiers. For `omission_limit_ext.v`, whose problems
  `hammer_dump` writes, this is also asserted with no prover, by
  `check-omission-limits.sh <directory> shapes`, the rule of
  `omission_limit_ext.vo` in `test-no-provers`.
- E and Vampire run for 15 s on the variant of each problem whose conjecture
  is `$false`, asked as a refutation question of `atp-lib.sh`, and on the
  problem with the option unset. With the option set each prover must
  refute the axioms; any other answer fails the test. With the option
  unset, a refutation of the axioms or a proof of the false goal fails the
  test, and at least one prover must search each of the two problems (see
  `check-consistency.sh` under `deptypes`).

### Documented deviations

A prover that is not on `PATH` is skipped, and the test fails when neither
is. `omission_limit_sealed_goal.v` and `omission_limit_poly.v` write their
problems with `hammer`, which writes none when it finds no ATP; their checks
are then skipped, and the shapes mode does not compile them.

## guard_expansion_bounds

### Enforced now

`guard_expansion_bounds.v` sets `Hammer MembershipBridge` (unset by default)
and prints the bundles of declarations whose guards are at enumerations and
subsets on a cycle, past the budget and within it, and, with the switch unset,
the bundles of the parts `off`, `ab-off` and `ba-off`. The Makefile compiles it
twice, under `OCAMLRUNPARAM=l=16384` and `l=32768`, each time with
`COQHAMMER_STAGE_R_LOG` naming a log of its own, and twice more, the standard
output and error apart, with the variable unset and naming a file in a
directory that does not exist; `check-guard-expansion-bounds.sh` asserts on the
outputs and the logs, up to fresh identifiers. No prover runs.

- The two outputs under the stack limits are the same up to fresh
  identifiers.
- The standard output with the unwritable log is the one with the variable
  unset, byte for byte, and the standard error holds one warning naming the
  file.
- `loopE`, whose constructor `rollE` has a payload over `loopE`, is regular,
  with the bridge and, in the part `off`, without it: the typing of `le0`
  and of `lrolled` is the atom `$HasType(_, loopE)`, the definition of
  `lrolled` keeps `rollE` applied to its proof, `lbase` has an equation for
  each constructor, and the inversion axiom of `loopE` guards its subject
  and the payload variable by that atom.
- `cycA` and `cycB`, one cycle through the payloads of `a1` and `b1`, are
  both regular whichever family the translation meets first, with the bridge
  (the parts `ab` and `ba`) and without it (`ab-off` and `ba-off`): the
  typings of `ca1` and `cb1` are atoms, `isa0` and `isb0` have an equation
  for `a1` and `b1`, both families have an inversion axiom, and the bundles
  of `cycA`, `cycB`, `ca1`, `cb1`, `isa0` and `isb0` are the same in both
  orders.
- `pbox`, whose payload is its predicate parameter, stays a subset when the
  predicate is a refinement (`pnest`: the typing holds the expansion of
  `{m : nat | m < n}` inside the payload) and is regular when the predicate
  holds two guards at `E6` (`pheavy`: the typing is the atom at
  `pbox($_lam)`).
- In the chain `E0`, ..., `E7`, each with two payloads over the one below,
  `E6` stays an enumeration and `E7` is regular, with the bridge and in the
  part `off`: the typing of `x7` is the atom and shorter than that of `x6`.
- The subset candidate `usub`, with a payload over `usub`, is regular: its
  construction `mku 0 p`, its partial application `mku 1` and its match all
  have the constructor `mku`, and the bundle of `usub` has its inversion and
  injectivity axioms.
- `W`, whose index pattern applies its parameter `f` to a sum of 2048
  copies of `n`, stays an enumeration at `W (fun _ => 0) 0 0` (`wtriv`): the
  pattern is counted once simplified, `O`, as the expansion emits it, and
  not as the redex of about 8000 symbols the class holds.
- `IxT`, whose fields do not mention its parameter, is past the budget at
  its formal parameter and within it at `IxT (fun _ => 0)`: the instance is
  regular as its declaration is. The definitions of `ix0` and `ix1` keep the
  constructor `ixc` applied, the typing of `ixu` is the atom, `ixget` has the
  equation of `ixc`, and the bundle of `IxT` has its inversion and
  injectivity axioms.
- `L`, whose payload `inhabited L` holds `L` as a term, is on a cycle
  through its bridge, which the payload asks for and which holds the
  expansion of the guard at `L`: `L` is regular, the typing of `xl` is the
  atom, and `L` has no bridge. In the part `off` no bridge is asked for,
  `L` is on no cycle, and the typing of `xl` is the expansion of its guard.
- Each lift that the translation mints at every conversion is an edge of
  the walk, which a fixture of its own exercises. `Lp`, whose payload
  `holds (exists _ : Lp, True)` is a proposition in term position, lifted to
  a `$_prop_` symbol, is regular: the typings of `lpx` and `lpc` are the
  atom, the definition of `lpc` keeps `lp1` applied, `lpm` has an equation
  for each constructor, and `Lp` has its inversion axiom, which guards its
  subject by the atom, and its discrimination axiom. In the chain `F0`, ...,
  `F7`, each with the payload `holds (forall x y : F<k>, x = y)`, `F6` stays
  an enumeration, whose expansion holds 63 `$_prop_` axioms, one per
  expansion of the guards below it, and `F7` is regular. `Llet` and `Lcast`,
  whose payloads hold a `let` and a cast around a proposition over the type
  itself, are regular. In the chain `Q0`, ..., `Q4`, each with the payload
  `forall p : pw, match p with pwc => forall x y : Q<k>, x = y end`, a case
  over the erased proof, `Q3` stays an enumeration, whose expansion holds 7
  lifted cases, and `Q4` is regular. A declaration cannot match on a
  variable around itself, so that lift makes no cycle.
- A `let` or a cast whose value is a type is followed into its value: the
  guard at the variable of a `let` is the guard at its value, and the axiom
  of a closed definition of a type is its unfolding, which holds the guard
  at the value. In the chain `Ha0`, ..., `Ha5`, each with the payload
  `let T := Ha<k> in forall x y : T, x = y`, `Ha4` stays an enumeration,
  whose expansion holds 40 unfolding axioms of `$_let_` symbols, and `Ha5`
  is regular; so with the payloads `inhabited (let T := Hl<k> in T) /\
  inhabited (let T := Hl<k> in T)` and `inhabited (Hc<k> <: Set) /\
  inhabited (Hc<k> <: Set)`, where `Hl6` and `Hc6` hold 126 unfolding axioms
  of `$_let_` and `$_cast_` symbols and `Hl7` and `Hc7` are regular. `Lt`,
  whose payload `let T := Lt in exists _ : T, True` reaches `Lt` through the
  variable of the `let`, is on a cycle and regular, with the bridge and,
  in the part `off`, with `Hammer MembershipBridge` unset. Each compilation
  runs under a timeout of 300 s, which an expansion that does not end
  exceeds.
- The definition of the symbol of a `let` is stated as the translation
  states it. In the chain `Hd0`, ..., `Hd7`, each with the payload
  `let Q := fun b : bool => forall x y : Hd<k>, x = y in Q true`, the
  definition of the symbol is the lifting of the function under its name,
  whose equation holds the two guards at `Hd<k>`: `Hd6` stays an
  enumeration, whose expansion holds 63 definitions of `$_let_` symbols,
  and `Hd7` is regular.
- A lift of a term that mentions the symbol of a `let` is built at each
  conversion of the `let`. In the chain `Hw0`, ..., `Hw6`, each with the
  payload `let T := Hw<k> in inhabited (Wb T) /\ inhabited (Wb T)`, the
  membership bridge of `Wb T` holds a symbol minted at each conversion and
  the expansion of the guard at `Hw<k>`. The translation builds it at each
  conversion and emits it unless building it mints a lift, which drops it:
  the bundle of `Hw5` holds the one bridge of the `let` of `Hw1`, whose
  value `Hw0` holds no `let`. `Hw5` stays an enumeration and `Hw6` is
  regular. `Eb`, whose payload nests 26 `let`s, each the sum of the
  previous variable with itself, stays an enumeration, whose expansion
  holds 26 definitions of `$_let_` symbols, one per `let`.
- In the chain `Hn0`, ..., `Hn6`, each with the payload `let f := fun o :
  option bool => match o with Some c => match c with true => ib (forall x
  y : Hn<k>, x = y) | false => true end | None => true end in f (Some true)
  = true`, a `let` of a function whose case on its argument holds, in the
  branch of `Some c`, a case on the argument `c` of the branch, whose leaf
  holds a proposition in term position with two guards at `Hn<k>`, `Hn5`
  stays an enumeration and `Hn6` is regular. The inner case, on a variable
  of the lift, `c`, is compiled inline in the definition of the symbol of
  the `let`, with no lift of its own.
- The parameters of the instance of a case compiled inline are converted
  in the constructor pattern of each of its equations. In the chain `Hp0`,
  ..., `Hp3`, each with the payload `let f := fun s : {forall x y : Hp<k>,
  x = y} + {True} => match s with left _ => true | right _ => false end in
  f (right I) = true`, the first parameter of the sum is a proposition in
  term position with two guards at `Hp<k>`, lifted at each conversion: the
  bundle of `Hp2` holds 14 patterns whose parameter is a lifted
  proposition, two per conversion of the `let`, `Hp2` stays an enumeration
  and `Hp3` is regular.
- A lift whose key in the translation holds a symbol minted at each
  conversion is built at each conversion, whether the symbol is in the
  lifted term or in the type of a variable of its context. In the chain
  `Hs0`, ..., `Hs4`, each with the payload `let T := Hs<k> in forall x : T,
  qs (fun b : bool => forall u v : Hs<k>, x = x)`, the variable `x` of the
  function has the type `T`: the bundle of `Hs3` holds
  21 lifted functions, one per conversion of a `let`, `Hs3` stays an
  enumeration and `Hs4` is regular.
- The indices of an occurrence are converted within its expansion wherever
  the occurrence is, in a shared lift too. In the chain `Hi1`, ..., `Hi4`,
  whose payload holds the function `fun c : bool => exists z : Ib t<k>, c =
  true`, where `Ib` is indexed by a proposition, `t<0>` is `True` and
  `t<j+1>` is `exists z : Ib t<j>, True`, the expansion of the guard at `Ib
  t<j+1>` converts its index three times, each a proposition in term
  position: the bundle of `Hi3` holds one lifted function and 39 lifted
  propositions, `Hi3` stays an enumeration and `Hi4` is regular.
- A shared lift is emitted once per problem, and an expansion that meets
  it holds its occurrence: the symbol of the lift applied to the free
  variables of the lifted term, for a case on a term that is not a variable
  too, whose link axiom equates it with the lift of the case on a variable
  applied to the converted term; `$_arrow(A', B')` for an arrow `A -> B`,
  its domain and codomain converted; and nothing for a membership bridge,
  an axiom with no occurrence. `Hb8`, with the payload `forall f : (forall
  b : bool, b = b -> Byte.byte), f = f`, `Hb2`, with the payload `forall b :
  Byte.byte, b = b`, and `Hb1`, with the payload `forall f : bool ->
  Byte.byte, f = f`, stay enumerations, `Hb1` also in the part `off`. In
  each bundle the axiom that holds the expansion of the guard at
  `Byte.byte` holds its last tag `xff`: the unfolding axiom of the lifted
  type of `f` (`$_type_` for `Hb8`, `$_arrow_` for `Hb1`) or the typing of
  `xhb2`. No axiom of the bundle but the membership bridge of `Byte.byte`
  holds a typing atom at `Byte.byte`, whatever its subject.
- Ordinary types over `Byte.byte` keep their classes: the record `Vrec`,
  whose proof field matches its byte, `vsel`, `{b : Byte.byte | match b
  with ... end = 1}`, `vnat`, a subset of `nat` whose predicate matches
  `Byte.of_nat n` twice, and `vfun`, a subset of `bool` whose predicate
  applies two functions over bytes. The cases of `vnat` and the functions
  of `vfun` are shared lifts whose axioms together hold more symbols than
  the budget. The typings of `xvrec` and `xvsel` hold the expansion of the
  guard at `Byte.byte`, with its tag `xff`, that of `xvnat` the guard at
  `nat` and that of `xvfun` the tags of `bool`, and no axiom of their
  bundles but the bridge of `Byte.byte` holds a typing atom at `Byte.byte`.
- The decider `vdec`, of type `forall l : list ascii, {List.Forall P l} +
  {~ List.Forall P l}` where `P` matches a character, is an ordinary
  declaration: the function and the case of `P` are shared lifts, and the
  typing of `vdec` applied holds the expanded guard at its `sumbool`.
- `U`, whose payload holds primitive strings, which the translation cannot
  read, is no enumeration: inside the expansion of the guard at `T`, of
  `xt`, the guard at `U` is its typing atom.
- In the part `prim`, the conversion of `pj1`, with 32 literals of
  primitive integers, is first made by the walk of the guard at `pR`, which
  stays an enumeration. The 32 literals of `pj1` are distinct, the literal
  of `pk`, converted afterwards, has a name none of the 32 has, and no
  bound variable of the part has the number of a literal.
- `Byte.byte`, the largest expansion among the extraction fixtures below,
  `sumbool` and `sig` stay expanded.
- Each log holds exactly the lines `class<TAB><declaration><TAB><parameters>
  <TAB><kind>` of `loopE`, `cycA`, `cycB`, `usub`, `L`, `Lp`, `Llet`,
  `Lcast` and `Lt` (`cycle`) and of `E7`, `F7`, `Q4`, `Ha5`, `Hl7`, `Hc7`,
  `Hd7`, `Hw6`, `Hn6`, `Hp3`, `Hs4`, `Hi4`, the instance of `pbox` at
  `pheavy`, and `IxT` at its formal parameter and at `fun _ => 0`
  (`budget`), and none for the instances that stay expanded, such as `pR`,
  `Ha4`, `Hd6`, `Hw5`, `Hn5`, `Hp2`, `Hs3`, `Hi3`, `Eb`, `Hb8`, `Hb2`,
  `Hb1`, `Vrec`, `vsel`, `vnat`, `vfun` and the `sumbool` of `vdec`, or
  that the translation cannot read, such as `U`.

The budget `opt_guard_expansion_budget` of `coq_transl_opts.ml` is 2048,
twice the largest count of the walk over the enumeration and subset
instances the extraction fixtures classify, measured with the bounds
disabled. The count estimates the number of symbols of the expansion: each
connective, binder, equation and atom term node, a constructor tag counting
4 and the size of its parameters, a guard at an instance on a cycle counting
as its atom, a lift that the translation mints at every conversion counting
its symbol, its axioms and all they hold at each meeting but the lifts the
translation shares, and a lift that the translation shares counting its
occurrence alone (see "Bounds on guard expansion" in `coq_erasure.ml` for
where the count differs from what is emitted).

| Fixture | Largest count | Instance | Next largest |
|---|---|---|---|
| `extraction_transl.v` | 1024 | `Byte.byte` | `sumbool` 171, `reflect` 75 |
| `extraction_deptypes.v` | 1024 | `Byte.byte` | `sumbool` 215, `BinOp` 51 |
| `extraction_indexed.v` | none | (declares only) | |
| `extraction_matches.v` | 1024 | `Byte.byte` | `sumbool` 215, `reflect` 55 |
| `membership_transl.v` | 8 | `bool` | `sig` 7 |
| `singleton_premises.v` | none | (no enumeration or subset) | |

No instance of these fixtures is on a cycle, and every one keeps its class
with the bounds as without them. The bundles these fixtures print are the
same with the bounds as without them, up to fresh identifiers, and so are
the problems they write, but for the premises whose leading guards the
clause factor states by their atoms, which it does only with the bounds,
and for the fresh identifiers that follow such a premise in its problem; a
problem with no such premise is byte for byte the one written without the
clause factor (see `guard_clause_factor`). The
committed assertions that these fixtures keep their expanded class are their
shape assertions -- `check-extraction-transl.sh` on `extraction_transl.v`,
which loads `extraction_matches.v`, `extraction_deptypes.v` and
`extraction_indexed.v`, the rule of `membership_transl.vo` in the Makefile,
and `check-singleton-premises.sh` -- and the exact set of log lines of
`guard_expansion_bounds`, which has none for `Byte.byte`, `sumbool` and
`sig`.

### Documented deviations

The budget bounds the expansion of one guard. A formula that holds several
guards within the budget is not bounded by it: the lifted predicate of
`pheavy` states two expansions of `E6`, and its axiom is about 38 KB.

One declaration can be expanded at one parameter class and regular at
another in one problem: `pbox` is a subset at `pnest` and regular at
`pheavy`. The axioms stated for the expanded instance say nothing of the
regular one, a loss of completeness, not a contradiction: E and Vampire,
asked for 60 s each whether the axioms of such problems are contradictory,
find no refutation.

The verdict follows the parameter as written. A predicate behind a
`Definition` is an atom of the payload, counted as its name, while the same
predicate written inline as a lambda is counted in full, so the two
instances can take different verdicts.

## guard_clause_factor

### Enforced now

The expanded enumeration guards in the leading binder prefix of one axiom,
the outer binders of a statement or the argument binders of an applied
typing, multiply its clauses by their numbers of alternatives. When the
product exceeds `opt_guard_clause_factor` of `coq_transl_opts.ml`, 8, each
guard of the prefix whose type gets a membership bridge is the typing atom
`$HasType(x, T)`, with the bridge of `T` in the same bundle; the others keep
their expansions. The product counts every expanded enumeration guard of the
prefix, bridged or not, so it is a function of the axiom. The prefix runs
through propositional premises: every guard of the prefix is an antecedent
of the same clauses, whatever premises stand between. The rule needs the
bounds of `guard_expansion_bounds` and `Hammer MembershipBridge`; subset
guards, the guards within premises and the body, and the statement of the
conjecture are unchanged. An axiom that takes no atom is translated by the
same calls as without the rule and consumes the same fresh identifiers, so a
problem or bundle with no such axiom is byte for byte the one without the
rule; one with such an axiom differs in that axiom, in the bridges it brings
and in the fresh identifiers that follow them.

`check-guard-clause-factor.sh` compiles `guard_clause_factor.v`, which sets
`Hammer MembershipBridge` (unset by default), in a temporary directory with
`COQHAMMER_DUMP_DIR` and `COQHAMMER_STAGE_R_LOG` set and asserts on its
output, its decision log and the problems it dumps.
A bundle is compared with its translation with the bridge off up to fresh
identifiers, which the bridges shift, and the part `pinned` byte for byte.

- The applied typings of `Ascii` (eight `bool` arguments, 256) and of
  `Quad` (four, 16) and the statement `five_all` with five `bool` binders
  (32) are their bundles with the bridge off with each `bool` guard of the
  prefix stated by its atom, and each bundle holds the bridge of `bool`.
  The applied typings of `negb` (2) and `andb` (4) and the statement
  `three_all` (8) are their bundles with the bridge off.
- `pw_mixed`, with a binder at `pw A` for `A : Prop` (3) and two `bool`
  binders (12), states the `bool` guards by atoms and keeps the expansion at
  `pw A`, whose type gets no bridge. That binder counts: the product is the
  clause factor of the axiom with every guard expanded, and an atom without
  its bridge would lose the guard.
- `after_premise`, `forall b1 b2 : bool, P2 b1 b2 -> forall b3 b4 : bool,
  ...` (16), states its four `bool` guards by atoms, the two after the
  premise included.
- `subset_mixed`, a binder at `{n : nat | n < 3}` before four `bool`
  binders (16), keeps the expansion of the subset guard, which does not
  count, and states the `bool` guards by atoms.
- The binders inside a premise (`inside_premise`,
  `forall c : bool, (forall b1 b2 b3 b4 : bool, ...) -> ...`) and under an
  existential (`under_exists`) are not in the prefix and keep their
  expansions.
- `ie_all`, with two binders at `ie true` of the indexed enumeration
  `ie : bool -> Set` with constructors `ie1 : ie true`, `ie2 : ie false` and
  `ie3 : ie true`, counts 9 and takes atoms: the expansion at `ie true` has a
  disjunct for each of the three constructors, the one of `ie2` with the
  index equation `true = false`, which is not simplified away, so the count
  of a binder is the number of disjuncts of its expansion. The bundle holds
  the bridge of `ie true`, with the same three disjuncts.
- A statement that is a definition unfolding to a product has no prefix:
  the axiom `five_def : all_five` is the constant `all_five`, and the
  equation of `all_five`, over five `bool` binders, keeps their expansions.
- The guards whose types get no bridge keep their expansions whatever the
  product: `pw A` at `A : Prop` (`pw_all`), `{0 = 1} + {0 <> 1}`
  (`sb_all`), `tag` at a cast, a let and a match on a proof (`cast_all`,
  `let_all`, `case_all`) and the type definition `flag := bool`
  (`flag_all`).
- `L`, which occurs as a term in its own payload, is on a cycle through its
  bridge and regular: the four guards of `l_all` are its typing atoms and
  `L` has no bridge, whether `l_all` or `xl` is translated first. With the
  bridge off, `L` is on no cycle, and the guards keep their expansions.
- With the bridge off, the applied typing of `Ascii` keeps its eight
  expanded guards.
- The decision log holds exactly the lines `atoms<TAB><axiom><TAB><product>`
  of the applied typings of `Ascii`, `Quad`, and of `P5` and `Pm`, which the
  problems of the goals about them hold, and of `five_all`, `pw_mixed`,
  `after_premise`, `subset_mixed` and `ie_all`, with their products, and none
  for an axiom that keeps its expansions or for the conjecture, the line
  `class<TAB>L<TAB>[]<TAB>cycle`, and the line
  `local_fact<TAB>q_all<TAB>-<TAB>none<TAB>not a family` of the one
  hypothesis that `Hammer LocalFacts`, a default, reads. With the log in a
  directory that does not exist, the output and the problems are the same
  and one warning names the log.
- In `five-goal.p` the premise `five_all` has five atoms and the conjecture,
  the same statement, five expansions. The premise is the same in
  `five-other.p`, another problem, and `five-on2.p`, made after the bridge
  was off for `five-off.p`, where the premise keeps its expansions, is
  `five-goal.p` byte for byte.
- In every dumped problem a `bool` typing atom outside the bridges comes
  with the bridge of `bool`.
- The part `pinned`, the bundles of `a_list`, `dep`, `three_all` and `andb`
  after a `Hammer_cleanup`, none of whose prefixes exceeds the factor, is
  `guard_clause_factor.expected` byte for byte, fresh identifiers included:
  their translation is the same with `opt_guard_clause_factor` at any value,
  and the file is regenerated with it at `max_int`, at which no guard is its
  atom.
- E's clausifier (`eprover --cnf --no-preprocessing`) makes one clause of
  the applied typing of `Ascii` with the bridge on and more than one with it
  off; the checker prints both counts (1 and 68 with E 3.5.11).
- E and Vampire run for 15 s on `ascii-cut.p`: the goal
  `Q ascii (Ascii true false ...)` cut down to `q_all`, the typing of
  `ascii`, the applied typing of `Ascii`, the bridge of `bool`, the
  definitions the writer adds for them and the conjecture. Each must prove
  it, and neither may prove it without the bridge. Neither may refute the
  axioms of `five-goal.p`, `mixed-goal.p` and `ascii-canary.p`, asked as
  refutation questions of `atp-lib.sh`, and at least one of them searches
  each.

A prover that is not on `PATH` is skipped, and the test fails when neither
is.

## pattern_rules_pred

### Enforced now

`Hammer PredicatePatternRules`, off by default, adds to the bundle of a
Prop-sorted family, after its generic inverse, the rule of each leaf of the
family's cover that is emitted, as `$_inversion_<family>$<n>`, `n` the
ordinal of the leaf. A leaf's rule is emitted when it simplifies (a
constructor eliminated or a field solved), states something, descends at
every recursive occurrence (the indices of the occurrence are strictly
smaller in total size than those of the atom, with no variable occurring more
often) and is not side: no node on its path was built with an axiom that
the translation of the family does not state. A rule may rest on the
injectivity of a constructor at a dependent field, which the injectivity
axioms of the constructor state too. Where the guards are stated, the
proof fields of a split constructor are premises of the rules below the
split: their propositions, or with `Hammer ClosureGuards` set the guards of
the proofs; where they are omitted, a proof field states nothing of its
own. With the switch off no cover is
computed and every problem is the one the translation writes without it.

`pattern_rules_pred.v` prints the switch before anything is translated, then
the bundles of `ev` and of its families `lastp`, at a type and a predicate
parameter with indices at the type and at lists of it, the mutual block
`Up`/`Side`, whose rules at successors grow the indices, `fw`, whose rule at a
successor states a fresh witness, `stepv` and `stk`, at indices that are not
constructor terms, `ond`, whose leaf states a lift, `pd`, at an index whose
constructor `ds` has a dependent field, `noidx`, with no index, the data
family `vec`, `pg`, `Itb` and `pq`, at indices whose constructors have a proof
field (`tg1 : forall n, n > 0 -> nat -> tg`), a Prop-sorted field followed by
a proof of it, and a field typed over an earlier proof field, `lb`, `ob`, `nb`
and `lu`, at `list bool`, `option bool`, `nat * bool` and `list unit`, types
that have membership bridges, and `Ptl`, at a type whose constructor `tl1` has
a field of type `dpair nat (fun _ => nat)`, and, with the guards stated, `Gv`,
whose second index has the type `wrapn n` of the first: set, as the first
translation of the process; unset; set again; with
`Hammer InversionGuardOmission` unset; and with `Hammer ClosureGuards` set. It
prints the cover of `Ptl` with the guards stated, the cover of `lb` computed
first and after `ob`, `nb` and `lu`, the covers of the families whose leaves
have no rule, the coinductive `cev` among them, the cover of `pd`, the covers
and the rules of `Side` and `Up` at a size allowance of once the inverse,
counts the covers that dumps compute, dumps a goal over `ev` and the closure
of `ev`, and dumps a goal over `pg`, `Itb`, `pq`, `Ptl`, `lb`, `ob`, `nb`,
`lu` and `ond` with the switch unset and set, with the guards omitted and
stated. The covers of `lb` and the dumps of the goal over `pg`, ..., `ond`
are made at the default of `Hammer MembershipBridge`, unset, and again with
it set.
`check-pattern-rules-pred.sh` asserts:

- The rules, the covers and the reasons are `pattern_rules_pred.expected`
  up to fresh identifiers.
- The switch is off by default. Every rule is closed, and each family with
  rules has exactly one generic inverse, printed before them.
- `ev` has `~ev(S(O))` and `ev(S(S(k))) -> Nat(k) & ev(k)` by default and
  `Nat(k) -> ev(S(S(k))) -> ev(k)` with the guards stated, and no rule at
  `O`. No rule of `lastp` states a guard before its atom by default; with
  the guards stated each states those of its parameters first.
- `Up` and `Side` have their rules at `O` alone, `Side`'s in its empty
  fiber; `fw`, `stk`, `ond`, `noidx` and `vec` have none, and `stepv` only
  its rule at `O`, since `S n + m` reduces to a successor. The skipped
  leaves give their reasons: `no simplification`, `recursion`,
  `says nothing` and `side axiom`. The leaf of the coinductive `cev` at
  `S(S(n))` is skipped for `recursion`: no recursion of a coinductive
  family descends.
- `pd` has its rules at `ds O v`, `v = vn`, and at `ds (S k) v`, both of
  whose leaves show `dependent=yes`.
- By default `pg` has its rules at `tg1 n O`, with `n > 0` a conjunct of
  the consequent, and at `tg1 n (S k)`, `Itb` at its three leaves, `pq` at
  `tq1 n p e O` and `tq1 n p e (S k)`. With the guards stated the proof is a
  premise: `pg`'s rule at `tg1 n (S k)` states `n > 0` after the guard of
  `n`, before its atom, and the leaves where `pg1`, `itb1` and `pq1`
  survive say nothing and have no rule. With `Hammer ClosureGuards` set the
  premise is the guard of the proof, and the rules are those of the default.
- With the guards stated `Gv` has its rules at `S(k)` and at `(O, wn O x)`,
  and the first states the guard of the second index `w` at
  `wrapn (S k)`, the type of `w` with the split of `n` substituted.
- `lb`, `ob`, `nb` and `lu` have rules by default. They have rules in the
  problem of the goal over them, and the cover of `lb` is the same computed
  first and after `ob`, `nb` and `lu`, at the default of
  `Hammer MembershipBridge` and with it set, where the membership bridges
  that their leaves' translations state are stated by the translation of
  the family too. `Ptl` has its
  rules at `tl1 d O` and `tl1 d (S k)` by default; with the guards stated
  the guard of the field of `tl1` states a lift that the translation of
  `Ptl` does not, and the leaves below that node, whose own translations
  state only what that of `Ptl` states, are skipped for `side axiom`, as
  `ond`'s leaf is by default.
- With the switch set the bundle of every family translated, `ond`'s
  included, is the one with it unset, rules left out, up to fresh
  identifiers: no lift axiom is added. Set, unset and set again in one
  process gives the first translation of the process.
- At the size allowance of once the inverse `Side` is not split and has
  no rule, and `Up` has its rule at `O`.
- A dump with the switch off computes no cover; with it on the closures of
  `vec` and of `noidx`, which has no index, compute none, and that of `ev`
  one.
- The rules of `ev` are the same, up to the names of bound variables, in
  the problems of a goal over `ev` with and without an unrelated hypothesis
  at 16 and at 256 predictions, which hold the declaration of `nat`, and in
  the closure of `ev`, which does not.
- The problem of the goal over `pg`, ..., `ond` with the switch set has the
  records of the one with it unset, by name up to fresh numbers, and the
  rules besides, with the guards omitted and stated, at the default of
  `Hammer MembershipBridge` and with it set.

## pattern_rules_data

### Enforced now

`Hammer DataPatternRules`, off by default, adds to the bundle of a regular
data family, after its generic inverse, the rule of each leaf of the
family's cover that is emitted, as `$_inversion_<family>$<n>`, `n` the
ordinal of the leaf. The conditions, the shape, the guards, the names and
the place of the rules are those of `Hammer PredicatePatternRules`, whose
emission is the same function; each switch selects the families of its
sort. A data family's rule states the subject `X` of the typing atom at the
leaf's indices and, for each surviving constructor, the equation of `X` with
its spine at the declaration's formal parameters, as the generic inverse
does; a leaf with no surviving constructor has the rule
`~HasType(X, I p π)`. A recursive occurrence is a field whose declared
type names a family of the block; it is read where the field's guard is
the typing atom of the family, and one in a type whose guard is no such
atom (`list (tree A n)`, `nat -> fan A n`, `forall k, fan_all A k`) is not
read, and its leaf is skipped for `recursion`. A family is split at a
constructor only where the mask of each informative field of the
constructor's terms is determined: the conclusion of the field's type,
head-reduced, is a sort, an inductive, a constant that does not unfold or
a variable that the split does not leave varying, or a term that mentions
no varying variable. A field typed by a varying variable, applied or not,
or by a stuck elimination that mentions one, may be a proof at an
instance, and its constructor's term is stuck: a type index instantiated
with a type and with a proposition, at which a constructor's field of that
type, of type `nat -> A`, `id A`, `id64 A`, which the head reduction does
not finish, or `forall n, P n`, or of a type that
matches on the index, is a datum and a proof, is not split there. With the
switch off no cover of a data family is computed and every problem is the
one the translation writes without it.

`pattern_rules_data.v` prints the switch before anything is translated,
then the bundles of `vec`, `fin`, `pv`, with a proof field, `tree`, `fan`
and `fan_all`, with occurrences in a field's type that its guard is no
typing atom of, `grow`, whose field at `S(k)` is at `S(S(k))`, `tyd`,
indexed by a type alone, `tyt`, by a type and a number, the mutual block
`dm`/`pm` of a data and a Prop-sorted family, the subset `pos`, the
enumerations `col` and `indexed`, `dnd`, whose leaf states a lift, `W` and
`H`, over `box A`, whose constructor `wrap` has a field of type `A`, `Wi`,
`Wp`, `Wm`, `Wl` and `Ws`, over boxes whose field is of type `id A`,
`forall n, P n`, a match on the box's parameter `b`, `list A` and `Type`,
`D`, `ev`, `dg` and `Dtb`, at indices whose constructors have a proof
field and a Prop-sorted field followed by a proof of it, and `Wd`, over a
box whose field is of type `id64 A`: set, as the first
translation of the process; unset; set again; with
`Hammer InversionGuardOmission` unset; and with `Hammer ClosureGuards` set. It prints the covers of the families whose
leaves have no rule or that are not split, `Wf` among them, over a box
whose field is of type `nat -> A`, counts the covers that dumps compute,
dumps a goal over
`vec` with and without an unrelated hypothesis at 16 and at 256
predictions and the closure of `vec`, and dumps a goal over `vec`, `W`,
`Wf` and `Wi` at a proposition, one over `D` and `indexed` each at
`nat` and at `True`, and one over `dg`, `Dtb` and `dnd`, with the switch
unset and set, the last with the guards omitted and stated.
`check-pattern-rules-data.sh` asserts:

- The rules, the covers and the reasons are `pattern_rules_data.expected`
  up to fresh identifiers.
- The switch is off by default. Every rule is closed, and each family with
  rules has exactly one generic inverse, printed before them.
- `vec` has exactly two rules, `X = vnil(A)` at `O` and, at `S(k)`,
  `Nat(k) & ?x. (A(x) & ?u. (vec A k(u) & X = vcons(A, k, x, u)))`
  by default; with the guards stated, `Type(A) -> Nat(k) -> vec A (S k)(X)
  -> ...`. `fin` has `~HasType(X, fin O)` and, at `S(k)`, `Nat(k)` and the
  disjunction of `X = F1(k)` and `X = FS(k, y)`, both constructors
  surviving with their predecessor fields solved.
- `pv` has its rule at `S(k)` with the payload `le(O, k)` as a conjunct and
  the spine `pvS(k, u)` with no slot for it; `dm`, in a block with `pm`,
  has its rule at `S(k)` with the payload `pm(k)`; `tyt` states the
  equation of its type index at each leaf. `tree`, `fan`, `fan_all` and
  `grow` have their rules at `O` alone, their leaves at `S(k)` skipped for
  `recursion`, since an occurrence in a field's type that its guard is no
  typing atom of is not read and the typing atom of `grow`'s field does not
  descend; `D` has its rules at `O` and at `S(S(k))`, both negations, its
  leaf at `S(O)` skipped for `no simplification`; `H`, split at its
  parameter, has its rules at `wrap A a` and `nobox A`, and `Wl` and `Ws`
  theirs at both constructors of their boxes. `tyd`, `W`, `Wf`, `Wi`, `Wd`,
  `Wp` and `Wm` are not split, `dnd`'s leaf is skipped for `side axiom`, `pos`,
  `col` and `indexed` have no cover, and the Prop-sorted `pm` and `ev` have
  no rule.
- With the switch set the bundle of every family translated, `dnd`'s
  included, is the one with it unset, rules left out, up to fresh
  identifiers: no lift or side axiom is added. Set, unset and set again in
  one process gives the first translation of the process.
- A dump of a goal over `vec` with the switch off computes no cover; with
  it set alone the closure of `ev` computes none and that of `vec` one; with
  `Hammer PredicatePatternRules` set alone the closure of `vec` computes
  none. The problems with no cover hold the generic inverse of `vec` and no
  rule of it.
- The rules of `vec` are the same, up to the names of bound variables, in
  the problems of a goal over `vec` with and without an unrelated hypothesis
  at 16 and at 256 predictions, which hold the declaration of `nat`, in the
  closure of `vec`, which does not, and in the problems of the goals at a
  proposition.
- At a proposition: `vec (a = a)` renders the closed proof in the slot of
  its parameter's type erased, `vcons$a3`, which no axiom of `vec` states;
  its rules state the spine of the declaration. `W`, whose type index is
  `nat` at `w1` and a proposition at `w2`, has its generic inverse, which
  states `wrap` with and without the field, and no rule, and so do `Wf`
  and `Wi` with `wrapf` and `wrapi`. The goal over `D` and `indexed`
  renders `ds` with three arguments at `nat` and at `True`, `I` among them,
  and `mk` with two at `nat` and one at `True`; its problem states the
  rules `D$1` and `D$3` alone, neither of which states `ds`, a generic
  inverse of `D` that states `ds` with three arguments only, no rule of
  `indexed`, and a generic inverse of `indexed` that states `mk` with two
  arguments only. The generic inverses of `vec`, `W`, `Wf`, `Wi`, `D` and
  `indexed` are the same with the switch unset and set.
- `dg` and `Dtb` have their rules at their three leaves in every guard
  setting. `dg`'s rule at `tg1 n O` states `n > 0` as a conjunct before the
  equation of `X` with the spine `dg1(n)`, which has no slot for it, by
  default, and as a premise after the guard of `n`, before its atom, with
  the guards stated.
- The problem of the goal over `dg`, `Dtb` and `dnd` with the switch set
  has the records of the one with it unset, by name up to fresh numbers,
  and the rules besides, with the guards omitted and stated.

## local_facts

### Enforced now

`Hammer LocalFacts`, on by default, adds after the axiom of a hypothesis
`h : I p u` of the goal's context its local fact `$_hinv_<h>$<I>`, a
closed formula with no antecedent, in the bundle of `h`. The hypothesis is
a local assumption, not a local definition; its type is a saturated
occurrence of a family whose generic inverse is stated at `p`: a regular
data family or a Prop-sorted family with an inversion, not `eq` and not a
connective; and an index of the family at a type comes with one at a data
position. A family with no index has one constructor. The fact is read
from the template of the inverse of `I` at `p`, its branches matched at
the indices `u` with the unconditional equalities of the context as the
local equalities: a branch that clashes is eliminated. They are the local
assumptions `e : s = t` of Leibniz equality whose carrier, as written, is
a saturated application of a data inductive; an equality under an
implication or another connective or binder, at a function type, at a
sort or at a proposition, and a local definition, are none. Their sides
are read as written, a local definition on a side not unfolded, where an
index is read through the value of a local definition. The names of the
equalities that the match of any constructor consulted, a clashing one's
included, follow the name of the fact, sorted and each once:
`$_hinv_<h>$<I>$<e1>...$<en>`; the fact follows from the axioms of those
equalities besides. Where at most two constructors survive and the match
simplifies the generic inverse at `u` (a constructor clashes, the family
has one constructor, a field is solved or a residual equation is
discharged), the fact is the disjunction of the survivors, each with its
unsolved fields as existential witnesses, their guards conjuncts, and for a
data family the equation of `h` with the constructor's spine; with no
survivor it is `$false`. Otherwise the fact is the conjunction of the
conjuncts that every survivor states and that mention no field, or there
is none. A guard at a solution that is the typing axiom of a hypothesis is
not stated again. The fact is a chain of layers, the first of them this
record: below the one survivor of a layer, each recursive field of a
family of the mutual block of `I` at `p`, up to the names of the bound
variables of `p`, whose indices descend from those
of the layer (the measure of the pattern rules, a hypothesis of the
indices counted as a variable, the indices and the targets both at their
unfolding by the equalities, which puts no equality in the name) has a
layer of its own, the constructors of its family matched at its indices
and attached as one more conjunct of the survivor, inside its witnesses;
breadth-first, the fields in telescope order. A layer leaves out the
conjuncts that the layers above it on its path state. A layer of two
survivors or of common conjuncts is attached and not descended into; a
layer with no record, or all of whose conjuncts are stated above it,
attaches nothing; a layer where nothing survives makes the whole fact
`$false`. The template of another family of the block is built where a
field of it is first offered a layer, and the templates of the other
families are kept as a prefix of the order they were built in: up to the
last one that a layer of the fact is matched at, those whose layers attach
nothing included, so that a lift a kept template may be linked to is kept
too. The names of the equalities are those of the layers of the fact. The
fact is within the bounds of `Hammer_spec_limits`, which cover the whole
fact: `hyp_survivors`
(2) for each layer, `hyp_layers` (8 layers, the first included),
`hyp_work` (4096 term nodes read, among them the sides of every equality
of the context, once, with the declarations, the declarations of another
family of the block, and in the match of each constructor of every layer
the targets at their unfolding by the equalities, so that an equality no
target reaches costs its reading alone), `hyp_size` (4096 nodes), and
`hyp_clause_factor` (4) times the clause estimate of the generic inverse
at `p`, its index formals universally quantified, at most `hyp_clause_cap`
(256), where an equality `eq A` put for a parameter and applied counts as
an atom; where that estimate is unknown no record is within the allowance,
and the decision log gives the reason `estimate` in place of `clauses`;
over a bound at the first layer
the conjunction of the common conjuncts is stated, or nothing, and at a
later one the chain stops there and the fact is the one with the layers
before it. The decision log gives the layers of a fact, and the bound that
stopped its chain as the reason `chain <bound>`; `chain layers` says that
entries that could have had a layer were left unvisited at the budget, not
that any of them would have had one. A family whose
constructors are not all among the declarations has no fact. The template
is built on trial: kept with the fact and dropped where there is none,
with the lifts it registers and the entries it adds to the caches of the
translation, so that a later translation of one of its terms mints the
lift again and links it as with the switch off. A problem states the fact
of a proof hypothesis only where no proof hypothesis earlier in the
context has the same fact up to bound names, whatever their types; the
fact of a data hypothesis is always stated. Only the fact axiom is left
out, and the provenance sidecar agrees with the problem. With the switch
off no template is started and every problem is the one the translation
writes without it.

`local_facts.v` prints the switch before anything is translated and, with
16 predictions, dumps the problems of goals after `intros`, with the switch
at its default, set, and unset and set again, writing the decision log. The
fixtures, each named in a comment for what it pins, are hypotheses of
`packet`, `vec` at `0` and at `S n`, `ev` at `2`, the dependent pair
`dpair nat fin`, `fin` at `S n` and at `0`, `appf` at `k`, whose index
`f n m` is stuck, `app3` at `S n + m`, `fin` at `k` next to `k = S m`,
`tri`, whose three constructors at `S n` share `P n`, two and sixteen
hypotheses of `fin (S n)` named `h`, `h'` and `x1`..`x16`, `J` at
`k y` and at `S k` and `1`, whose field of type `Tn n` is solved, `lfam`
of the module `LfMod`, `lifted` at `nat -> nat`, whose template lifts
the arrow types of its fields, and `wq` at `bool` and `true`, whose
template lifts `fun x => (x + m, true)`, of which the conjecture's
`fun x => (x + 3, true)` is an instance, `Ptl` at a variable index, a
family with no parameter whose template lifts the `fun _ => nat` of the
type of a field, as its generic inverse does, and `fin 2` next to the
globals `gfin`, an assumption, and `gfin_opaque`, an opaque constant,
both of `fin 2`; the controls are assumptions of `nat` and `list A`, a local
definition, an equation, a function, `isT bool`, whose only index is a
type, `two_p`, a Prop-sorted family with no parameter and no index, the goal
with no hypothesis introduced, the section variable `hh : fin 3`, which
`Hammer_dump_transl` translates after `hammer_transl` registered it and a
goal dumps then, and `blk_mark 1` with a constructor blacklisted and with
both visible. It dumps `fin (S n)` and `tri` at each bound and past it,
and `fin (S n)` with the work under and at the work of its declarations.
With the switch set again it dumps the equalities: `fin k` next to
`k = S m` after it and as `S m = k`, next to `A -> k = S m`, next to
`k = 0`, next to two equalities for `k`, next to the cycle `k = S j`,
`j = S k`, next to `k = n + m` and next to `k = S (n + m)`; `clp k 0`
next to `k = S j`, through which alone `clp1` clashes, and alone; the
identification of parameters, `t : Tp a`, `e : t = mkTp (0 + a) true` and
`h : Qp a t`, with `e2 : 0 + a = a` and without; `ev 2` before `ev k` next
to `k = 2`, two hypotheses of `ev 2` in both orders of their names, two
of `fin (S n)` and two of `tri (S n)`; `fin k` next to `k = S m` at
`hyp_work` 63 and 64, at 64 next to equalities at a function and at a
proposition, and next to `0 = 0` at 65 and 66; `B12 g1 k`, a family of
twelve constructors, next to three equalities that no target reaches, at
295 and 296; and `F8 k1` next to `k_i = o8 k_(i+1) ... k_(i+1)` for
`i = 1 ... 21`, whose unfolding is exponential.
With the switch set again it dumps the chains, over the families of
`chain_defs.v`: `ev` at `S (S (S (S n)))` and at `5`; `ev` at `S (S k)`
next to `k = S (S m)`; `tw` at `S (S a)` and `S b`, two sibling fields;
`gw` at `true` and `S (S k)`, whose second layer has two survivors; `nd`
at `S k`, whose field is at a fresh index; `vec A (S (S k))`; the mutual
`evn` at `S (S k)` and `odd` at `S k`, alone and together in both orders;
and the mutual data family `evl (nat -> nat)` at `S (S k)`, whose sibling
`odl` has a field `bool -> A`. Then `tw` with `hyp_layers` 2, and `ev`,
`ev` next to the equality and `evl` with 1; and the cutoffs: `ev` at
`S (S (S (S n)))` with `hyp_work` 49, 71 and 72, `hyp_size` 24 and 25 and
`hyp_clause_cap` 2 and 3, `evl` with `hyp_work` 113 and 175 and
`hyp_size` 98; `ev` at `S (S k)` next to `k = S (S m)` and
`m = S (S p)`; `pp True` at `S (S (S (S n)))`, a proof parameter; the
mutual `ta (nat -> nat)`, whose siblings `tb` and `tc` have the fields
`bool -> A` and `nat -> A`, at `S x` and `S (S y)` and at `S (S x)` and
`S y`, the first with `hyp_layers` 1 and the second with 2; and `ev` with
the switch unset. Last, with the switch set again, it dumps the families
it declares after the other dumps: `ql nat (fun y => y > 0)` at
`1 :: 2 :: l`, whose parameter `Q` a field applies; `nl (fun y => y > 0)`
at `S (S n)`, whose field is at the parameter `fun y => Q (S y)`;
`r2 nat eq l nil`, a relation `R` put to `eq`; and `ql nat (eq 0)` at
`n :: nil`. Then it dumps `Psel` at
`fun x => match x with sel1 => nat | sel2 => bool end`, whose template
reduces the application of the parameter in the type of a field to an
arrow type at a match on `sel`, with the switch set and unset, each dump
followed by `Hammer_dump_transl` of `rt_arrow`, at `nat -> bool`, which
keeps the translation state that the dump left.
`check-local-facts.sh` asserts:

- The facts, up to fresh identifiers, and the decision log, which names
  the record of each hypothesis and its reason, are `local_facts.expected`.
- The switch is on by default. `Hammer_spec_stats` counts no template
  with the switch unset, one for each hypothesis of a family, and none for
  a global, an assumption of no family, a local definition, an equation, a
  function, `isT bool`, `two_p` and `hh` in the diagnostic; among the
  chains one more for the sibling family offered a layer, `odd` for `evn`,
  kept, `evn` for `odd`, whose layer has no record, and `odl` for `evl`,
  none where the layer budget stops the chain first, and none for `odl`
  where its declarations are refused.
- The chains. `ev` at `S (S (S (S n)))` has two layers, `ev(S(S(n)))`
  retained and `ev(n)`; `ev 5` has `$false`, of three layers; `ev` at
  `S (S k)` next to `e : k = S (S m)` has `ev(k)` and `ev(m)`, named
  `$_hinv_h$spec_defs.ev$e` for its second layer, and with one layer no
  `$e`. `tw` has three layers, and with `hyp_layers` 2 the second sibling
  is left as its atom. `gw` has two layers, the second the disjunction of
  `gw1` and `gw2`; `nd` one. The equation of the second layer of
  `vec A (S (S k))` is of the field of the first, its witness. The facts of
  `evn` and `odd` are the same alone, and together in either order. `ev` at
  `S (S k)` next to `k = S (S m)` and `m = S (S p)` has `ev(k)`, `ev(m)`
  and `ev(p)`, named `$_hinv_h$spec_defs.ev$e1$e2`: its second layer,
  matched through `e1`, descends at the unfolding. `pp True` states
  `p(True)` once for its two layers.
- The siblings. At `S x` and `S (S y)` the layer of `tb`, built first,
  attaches nothing and that of `tc` is attached, and the problem has the
  typings of `bool -> nat -> nat` and of `nat -> nat -> nat` that their
  templates lift, which the problem of one layer lacks; at `S (S x)` and
  `S y` the layer of `tb` is attached and that of `tc`, built after it,
  attaches nothing: the problem has the first typing, not the second, and
  is that of `hyp_layers` 2, where `tc` is not built, up to fresh
  identifiers.
- The cutoffs. `ev` has no fact with `hyp_work` 49, the fact of one layer
  with 71, `hyp_size` 24 and `hyp_clause_cap` 2, and that of two with 72,
  25 and 3: the first layer is 50 nodes of work, the second 22 and the
  third 17; the fact of one layer is of size 19 and 2 clauses, that of two
  of 25 and 3. The problem of each cut at its second layer is that of one
  layer, up to fresh identifiers, and the problem with no fact is that with
  the switch unset. `evl` has the fact of one layer with `hyp_work` 113,
  under the 24 nodes of the declarations of `odl`, with 175, where its
  template is started and dropped, and with `hyp_size` 98, and each problem
  is that of one layer: the typing of `bool -> nat -> nat` that the
  template of `odl` lifts is in the problem of two layers alone.
- The parameters. The fact of `ql` at `fun y => y > 0` has two layers,
  the parameters of its field the same as those of the hypothesis up to
  bound names, and that of `nl` one. The fact of `r2 nat eq l nil` is
  `l = nil`, and that of `ql nat (eq 0) (n :: nil)` states `0 = n` as the
  atom of `=` at three arguments, both within the clause allowance.
- `fin k` next to `k = S m`, before or after it, in either orientation, has
  the fact of `fin (S m)`, `$_hinv_h$spec_defs.fin$e`; next to
  `A -> k = S m`, to `k = n + m` and to the cycle it has none, and next to
  `k = 0` it has `$false`, from a contradictory context. The first of two
  equalities for `k` is in the name, the second not. `clp k 0` next to
  `k = S j` has the fact of `clp0` alone, named after `e`, which only the
  clashing trial of `clp1` consulted. With `0 + a = a` the field `b` of
  `qp` is solved to `true`, `$_hinv_h$local_facts.Qp$e$e2`; without it the
  equation of the two constructors is left, `b` a witness,
  `$_hinv_h$local_facts.Qp$e`, and `0 + a` is the term `add(O, a)`.
- The problem of `ev 2` before `ev k` next to `k = 2` states the fact of
  the first alone; that of two hypotheses of `ev 2` the fact of the
  outermost, in both orders of their names; that of two hypotheses of
  `fin (S n)` both, and that of two of `tri (S n)` both, the same formula
  `P n`. The provenance sidecar of each names exactly the
  formulas of the problem and binds the problem's bytes.
- Only a registered hypothesis has a fact: `gfin` and `gfin_opaque` are in
  the problem where `h : fin 2` has its fact, and have no fact and no line
  in the decision log; `hh` has its typing and no fact in the problem of
  `Hammer_dump_transl`, and no line in the decision log there, and has its
  fact in the problem of the goal.
- Every fact is closed. `$_hinv_h'$spec_defs.fin`, written
  `$_hinv_h~q$spec_defs.fin`, `$_hinv_x1$spec_defs.fin` and
  `$_hinv_m$local_facts.LfMod.lfam` are among the names, and each of the
  two and the sixteen hypotheses of `fin (S n)` has a fact of its own,
  whose equation is of that hypothesis alone.
- The fact of `x : fin 0` is `$false`, with the guards omitted and stated.
  `blk_mark 1` with its constructor `BlkHiddenOne` blacklisted has no fact.
- The fact of `h : fin (S n)` is the same at 16 and 256 predictions, with
  `fin` among the predictions and without, with the guards omitted, stated
  and closed, and with the switch set again; the fact of `packet` is the
  same with the guards stated, and under `Hammer ClosureGuards`, where a
  proposition is the atom `p` of its term in the whole problem, it states
  `p(P(i))` for `P i`.
- The whole problem with the switch set is the one with it unset, up to
  fresh identifiers, where there is no fact: for `lifted (nat -> nat) k`,
  whose dropped template lifted
  `nat -> nat`, for `wq bool true k`, whose dropped lift no lift of the
  conjecture is linked to, for `Ptl z`, whose dropped lift of
  `fun _ => nat` the generic inverse of `Ptl` lifts again, its link to the
  closed lift of `fun _ => nat` included, which the problem with the switch
  unset is required to have, for `Psel` at a match on `sel`, for the
  controls and the goal with no hypothesis. So is the problem of
  `rt_arrow` after the dump of `Psel`: with the switch unset it is
  required to state no theory of `sel`, and with it set the dropped
  template, whose arrow type is at a match on `sel`, adds none. The
  problem with the switch at its default is the one with it set. Where
  there is a fact the problem adds the fact alone, for `fin (S n)`,
  `packet`, `tri` and `fin k` next to `k = S m`, the first and the last at
  the default too, and for
  `lifted (nat -> nat) 0` the typings of the three arrow types of its
  template besides, that of `bool -> nat -> nat`, the type of the field of
  the eliminated `ls`, among them.
- At the bounds, set by `Hammer_spec_limits`: `fin (S n)` starts no
  template with `hyp_work` 20, under the 21 nodes of its declarations, and
  starts one and has no fact with 21, where the matches stop it; it has
  its fact with `hyp_work` 62 and none with 61, with `hyp_size` 27 and none
  with 26, with `hyp_clause_cap` 2 and none with 1, and with
  `hyp_clause_factor` 1 and none with 0; with `hyp_survivors` 3 the fact
  of `tri` is the disjunction of its three constructors, `P n` hoisted.
  `fin k` next to `k = S m` has its fact with `hyp_work` 64 and none with
  63: the declarations, 23 nodes with the sides of `e`, the matches, 40,
  the target `k` counted at its unfolding `S m`, and the typing of `m`, 1.
  Next to equalities at a function and at a proposition, which are not
  collected, it has its fact at 64; next to `0 = 0`, collected and
  reaching no target, it has none at 65 and has it at 66, its reading
  alone charged. `B12 g1 k` next to three equalities `x_i = S y_i` has
  the fact `P k` at 296 and none at 295: their sides are read once, and
  the twelve matches do not count them. `F8 k1` has no fact, for the
  work: the unfolding of `k1` saturates the count at once.
- The file ends with every limit at its default; so do
  `pattern_rules_pred.v`, `pattern_rules_data.v` and `spec_cover.v`, whose
  checkers assert it the same way.
- The size and the clause estimate of the fact of `h : fin (S n)` are
  printed: 27 nodes and 2 clauses.

`local_facts_clauses.v` dumps the goal over `h : fin (S n)` with the switch
set, and `check-local-facts.sh clauses` requires E's clausifier
(`eprover --cnf --no-preprocessing`) to make 2 clauses of its fact. It
dumps the problems of the chains cut off too, `ev 5`, `tw` with
`hyp_layers` 2, `ev` at `S (S (S (S n)))` with no fact and cut at its
second layer by the work, the size and the clauses, and `evl` cut at its
second layer by the work and the size, and E's clausifier must accept each
of the eight, and the file must end with every limit at its default.

The local facts have canaries of both kinds in `local_fact_canaries.v`.
With the switch set, one goal over a hypothesis of each of `packet`, `vec`
at `0`, at `S n` and at `S (S n)`, a chain of two layers, `fin` at `S n`,
`ev` at `2`, the mutual data family `evt` at `S (S n)`, a chain through
its sibling `odt`, and `dpair nat fin`, at
96 predictions, so that the premises hold the declaration of every family
and of `nat`, and the goal of `x : fin 0`, are dumped with the guards
omitted, stated and closed, and so is a goal over `fin k` next to
`e : k = S m`, `q : Qp a t` next to `et : t = mkTp (0 + a) true` and
`e2 : 0 + a = a`, `q2 : Qp a2 t2` next to `et2 : t2 = mkTp (0 + a2) false`
and the hypotheses `t` and `t2` of `Tp`. For each problem
`check-consistency.sh` removes the conjecture and every local fact
`$_hinv_<h>$<family>`, checks that the facts and the lines kept add up to
the lines of the problem, and requires one fact for each family and three
for `vec`, and in the problem of the equalities one for `fin`,
`$_hinv_f$...fin$e`, two for `Qp`, `$_hinv_q$...Qp$e2$et` and
`$_hinv_q2$...Qp$et2`, and two for `Tp`; it then poses each fact as the
conjecture of the problem without them: Vampire must prove it within the
limit of the other canaries, or else E, with the axioms of the equalities
among the rest of the problem. Each problem of the families as dumped,
with its facts and the conjecture replaced by `$false`, is a refutation
question that no prover may refute, and E or Vampire must refute each
problem of `fin 0`.

## rule_invariance

### Enforced now

`rule_invariance.v` sets `Hammer PredicatePatternRules`,
`Hammer DataPatternRules` and `Hammer LocalFacts` and dumps the problems of
goals over a hypothesis `h` of `ev` at `S (S (S (S n)))`, `fin` at `S n`,
`vec bool` at `S (S n)`, `packet`, the polymorphic predicate `allp` at a
lambda and `fam_c`, indexed by a block of three mutual fixpoints, with
`Hammer MembershipBridge` at its default, unset, and those of the goal over
`vec bool` again with it set; `check-rule-invariance.sh` asserts on the
output and the dumps. Records are
compared as `canon-rules.py` prints them: the names of records read back
from the writer's escapes, the defining axioms of each lifted symbol a
record mentions appended to it, the variables of each formula renamed in
order of occurrence in it and the symbols the translation mints in order
of occurrence in the record with its definitions, the number of a bridge
too, and the encodings the writer chooses for a typing or an atom
normalized. The prefixes and the normal form are those of `eval/tools`,
which the script imports; `test-canon-rules.sh` first checks it on
problems written by hand that differ only by their numbers, by the
writer's encoding or by the names a formula binds, and on names that hold
a prime.

- The generic inverse and the rules at the patterns of each family, and
  the local fact of `h`, are the same at 16, 128 and 1024 predictions,
  with an unrelated lemma declared, and in the problems `hammer_replay_min`
  writes from a core naming one rule alone (the cores `rule-*.out`) and the
  fact alone (`hinv-{ev,fin,vec,allp,famc}.out`, `hinv.out` for `packet`);
  each family but `packet` has a rule at a pattern. The problem minimized
  to the rule of `ev` holds no inverse of `nat`, which the one at 1024
  holds.
- Each problem holds exactly one generic inverse of each family it states.
  With 2 and 16 inhabitants of `fin`, half of them variables of
  `fin (S n)` and half functions into it, each has one typing axiom
  `$_typeof_<c>`, each function its applied typing and each variable a local
  fact, and the problem one inverse of `fin`.
- For `ev`, `fin`, `vec`, `allp` and `fam_c`, the records of the bundle
  but the rules have the same names, up to fresh numbers, with the pattern
  rules switched on and off; the bundle with them states the rules of the
  goals, and the one without them none.
- The bundles of `ev` and `vec`, each translated first, second, and again
  after `Hammer_transl` without `Hammer_cleanup`, state the rules of the
  goals, and so do the goals over both in either order, whose facts are the
  same, that of `ev` the fact of the goal over `ev` alone.
- A cover cut by the work (`cover_work` 60 for `ev`, 100 for `fin`)
  states no rule at a pattern and the generic inverse of the full cover.
  The cover of `ev` is cut at a leaf that is not its root, after a leaf
  decided before it (`stop=no`); that of `fin` at its root. The local
  facts of `ev` at `S (S (S (S n)))` and of `evl` cut by `hyp_work` after
  an admissible first layer are those cut by `hyp_layers` 1, and differ
  from the facts of every layer; in the four dumps of a fact cut short the
  generic inverse and the rules of `ev`, or of `evl`, are those of the
  goal with no limit lowered. Each dump of a cutoff holds one generic
  inverse of the family cut.
- With `Hammer MembershipBridge` set, the goal over `vec bool` at 16, 128
  and 1024 predictions states the rules of `vec` and the fact of `h` of the
  goal at the default.
- In every dump the lifted symbols of the rules and facts are defined, a
  bridge is present wherever a type with a bridge in some dump of the same
  setting of the bridge is a term of them, each applied arity of a constant
  has its arity axiom, no predicate is a term and no name is that of two
  records. The goals over `vec bool` hold one bridge of `bool` with
  `Hammer MembershipBridge` set and none at the default, and the fact of
  `h` over `allp` carries the defining axiom of the lift of its lambda. E's
  clausifier accepts every dump.
- The file ends with every limit of `Hammer_spec_limits` at its default.

### Documented deviations

E's clausifier is run with `--definitional-cnf=4` besides
`--cnf --no-preprocessing`: without definitions it runs out of time and
memory on the induction principle of `Corelib.Init.Hexadecimal.uint`, a
library premise selected for `vec` at 1024 predictions, whose clausal form
is exponential.
