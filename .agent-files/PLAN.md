# Specification extraction for dependent inductives

Design: `$PROJ_DIR/notes/spec_extraction.md` §§9–11. Code baseline: `ba29cd0`. See [PLAN-operations.md](PLAN-operations.md) for reconstruction, prover status and timeout changes, and [the evidence index](evidence/README.md) for measurements and limitations.

## Translation summary

The target is **untyped first-order logic with equality**. The translation separates the **representation** of a value from its **specification**: proof fields disappear from constructor terms, but the propositions they establish remain in formulas.

### Terms, propositions, and guards

* `⟦t⟧` is the **erased term**. A represented constructor retains its informative arguments in their original slots and omits proof arguments.
* `⟨P⟩` is the **formula** translating a Rocq proposition `P`.
* `G(w,A)` is the **guard** asserting that target term `w` inhabits Rocq type `A`. An informative binder `∀ x:A, P` translates to `∀x. G(x,A) → ⟨P⟩`; a proof binder contributes a logical premise rather than a term argument.

A named function keeps its name. A fixpoint is translated into recursive equations over its own constant, and the other components of a mutual block are named by their own constants (§3.5), so `even(S(k)) = odd(k)` is stated over the two symbols every other formula uses.

For a **regular data family** `I`, membership stays atomic: `G(w,I p i) = HasType(w,⟦I p i⟧)`. It is not expanded into constructor cases at every occurrence. Existing special representations remain: an empty data type has guard `⊥`; an enum uses a disjunction of tag, payload, and index conditions; a validated subset is represented by its carrier, so `G(w,{x:A | P x}) = G(w,A) ∧ ⟨P w⟩`.

### The specification extracted from a constructor

Write an inductive declaration and one of its constructors schematically as:

```text
I : ∀ p i, s
c : ∀ p a, I p (t_c(p,a))
```

Here `s` is the result sort, `p` the tuple of parameters, `i` the tuple of indices, `a` the constructor fields (each may depend on earlier fields), and `t_c` the result indices. The result indices are read once, by the shared **index-term reader** (§3.1): constructor heads are exposed, and a term that does not reduce to one is kept as the declaration wrote it, over the named function. At a target fiber `I p u`, match `t_c(p,a)` against `u` at the informative index positions. A justified constructor clash rules out `c`. Otherwise matching yields a substitution `σ` for solved fields and residual equations `E`. An undecidable comparison remains an equation; it does not eliminate the constructor.

The **constructor branch** is:

```text
∃ unsolved informative fields.
    guards of informative fields
  ∧ translated propositions of proof fields
  ∧ residual index equations E
  ∧ w = ⟦c p a⟧                         [data families only]
```

Apply `σ` throughout, including in dependent field types. A solved informative field no longer needs a witness, but its guard remains, and its solution fills its original constructor slot. A proof field contributes its proposition, not a witness or a constructor argument.

### Where the specification is emitted

| Form | Meaning |
|---|---|
| **Constructor typing** | The introduction direction, in each data constructor's own bundle: `∀ p a. field guards → proof payloads → HasType(⟦c p a⟧, ⟦I p t_c⟧)`, stated directly next to the existing lifted membership. |
| **Generic inverse** | One per eligible declaration: `∀ p i [w]. K → A → ⋁ branches`. For data, `A` is `HasType(w,⟦I p i⟧)`; for an inductive predicate it is `⟨I p i⟩`, with no subject `w`. `K` contains the retained outer guards. Simplify the inverse **in place**, never by appending a second version. |
| **Pattern rule** | Specialize the inverse at a constructor-shaped index pattern when matching saves search. No surviving constructor gives `K → ¬A`. A function of the declaration alone. Keep the generic inverse for arbitrary indices. |
| **Local fact** | For a goal hypothesis in a reduced fiber, the specialized constructor disjunction as a closed, unconditional fact in the hypothesis's own bundle. It is a function of the goal context and the declarations, not of which premises were selected. Where a full fact is not admitted, a witness-independent conjunct present in every surviving branch may be emitted instead. Do not emit both. |

For example, from `ev0 : ev 0` and `evSS : ∀ n, ev n → ev (S (S n))`, specialization at `S(S(k))` eliminates the `ev0` branch and solves `n := k` in the other. With its outer guard omitted, the rule is **`ev(S(S(k))) → Nat(k) ∧ ev(k)`**; the `Nat(k)` on the right is a recovered field guard, not an antecedent to discard. With the guard retained, it is stated on the rule's own variable: **`Nat(k) → ev(S(S(k))) → ev(k)`**, never `Nat(S(S(k))) → …`.

### Guard policy and limits

`Hammer InversionGuardOmission` is planned **on by default**. It may omit an outer parameter or index guard when the variable occupies a stable, retained slot in the antecedent family atom and the variable's own type exposes a regular data inductive. Keep guards for opaque carriers. Eligibility is **per guard**. It never removes the family atom, a proof payload, or a consequent guard. `ClosureGuards` overrides it. This omission is an ATP heuristic, not an implication valid in every untyped model.

`Hammer ConstructorTyping`, also planned **on by default**, is its sound complement: a retained guard such as `Nat(S(k))` then follows from `Nat(k)` by one Horn clause instead of five inferences through the lifted arrow type. It serves every guarded premise, not only inversions.

Optional output is bounded **per declaration and per hypothesis**, never by an allowance shared across a problem, so a rule's presence does not depend on the other premises. Reaching a limit leaves the generic inverse or the last complete fact intact. The ATP uses these formulas for search; Rocq checks the reconstructed proof of the original goal.

## 1. Product, trust boundary and rule basis

Extract first-order specifications from constructor declarations, in the OCaml translator. The ATP uses those specifications to search for useful premises. Reconstruction proves the **original Rocq goal**, and Rocq's kernel checks that proof. Neither an ATP status nor a generated inversion rule is accepted as a Rocq proof. Record the assumptions of reconstructed proofs separately from success.

**Rule basis.** A formula is emitted because it translates a statement provable in Rocq from the inductive declaration (for a local fact, from the goal context), at the erased representation the translator actually uses. This includes the generic inverse. When a formula uses fresh auxiliary predicates for constructor discrimination, justify their introduction by expansion of any model with pairwise disjoint constructor images. A rule is **not** required to be derivable in first-order logic from the other formulas of the same ATP problem. Three consequences follow, and the tests of §6 pin each one.

* A declaration's rules are a function of the declaration and the option settings. Cache the rules with the declaration's other axioms. Across premise slices and minimization require the same rule IDs, owners and formulas up to renaming of binders and auxiliary symbols with their defining axioms. Check the final writer's problem-specific arity and predicate bridges on each slice.
* A hypothesis's local fact is a function of the goal context and the declarations in `Defhash` (which holds every accessible declaration, selected or not: `Provers.prepare_atp`). It is present whenever the hypothesis is.
* No rule consults which premises were selected, and none is conditioned on another bundle being delivered. Constructor disjointness and injectivity are used wherever the translator *would* state them for those constructors, whether or not the index type's discrimination and injectivity axioms are in the slice. There is no index of delivered formulas and no per-problem dependency map; an axiom's owners are recoverable from its name (PLAN-operations S0.1).

The side conditions that remain are **representation conditions** (§3.2): a rule must be stated on the spines, proof masks and constructor symbols the translator emits for every value it covers. The one formula class outside this basis is guard omission (§2), a deliberate heuristic.

Use specific transformations on the existing terms, telescopes and formula representation in `coq_erasure.ml` and `coq_transl.ml`. Justify each schema once and enforce its side conditions where the formula is constructed. Do not generate proof objects, run a general FOL proof checker, or serialize and reparse an ATP problem to perform extraction. Keep `tptp_out.ml` as the ordinary final writer. With no enabled or eligible transformation, use the existing path without building candidates. [SpecRules.v](SpecRules.v) is an offline Rocq companion covering substitution, branch elimination, hoisting, chain expansion, guard decomposition and worked fibers; it is not part of translation or replay.

The unit of extraction is a constructor telescope with a result family, not a named datatype. For each constructor, match its result indices against the target indices, apply the resulting substitution throughout the telescope, and expose the surviving fields, proof payloads and residual equations as one alternative of the inverse. Test the emitted formulas across families with different constructors, index patterns and erasure behavior; no admission or rewrite rule depends on a fixture name.

**Switches.** Each is an option in `opt.ml` backed by a `ref` in `coq_transl_opts.ml`. With all of them off the output is the baseline's, byte for byte, except for the constructor inventory and discrimination repairs (§2) and mandatory guard-expansion bounds (§5).

| Option | Stage | Lands | Effect |
|---|---|---|---|
| `Hammer InversionGuardOmission` | 2H | on | Omit covered outer guards of elimination rules (heuristic). |
| `Hammer ConstructorTyping` | 2T | on | Applied first-order typing in each data constructor's bundle. |
| `Hammer MutualFixpoints` | 3M | on | Name the other components of a mutual fixpoint block by their own constants. |
| `Hammer IndexTerms` | 3I | on | One reader for every consumer of a constructor's result indices. |
| `Hammer InversionSimplification` | 3R | off | Solve bare fields in the generic inverse, in place. |
| `Hammer PredicatePatternRules`, `Hammer DataPatternRules` | 4 | off | Declaration pattern rules. |
| `Hammer LocalFacts` | 5 | off | Local facts and chains for goal hypotheses. |

"On" is a planned default under the release gate of §7. "Off" is selectable and adopted by §7.

## 2. Generic inverse, guard policy and constructor typing (§9.1)

Emit **exactly one generic inverse** whenever the existing translation emits one. Keep its name `$_inversion_<family>` and its place in the declaration bundle. Simplify its body in place. Do not append a guarded copy, a guard-omitted copy, or an equivalent unsimplified root. Keep the generic rule for symbolic indices even when pattern rules are present. Use the kernel packet's constructor identities and order. A search filter can hide any individual telescope. Check availability against the full inventory before classification, inversion, specialization or propositional case bounds. A data match can still state each available constructor's equation using its original branch number.

**Stage 2H (default on):** add `Hammer InversionGuardOmission` in `opt.ml`, backed by `ref true` in `coq_transl_opts.ml`. In the default inversion path in `add_inversion_axioms0`, omit an outer informative parameter/index guard only if the variable is retained in a typed argument slot of the inductive predicate atom or regular-family membership atom, directly or through saturated, retained constructors. Use the instantiated source telescope and the translator's actual proof masks and constructor representation. Decide coverage per guard, on its path in the antecedent. The slot type must agree with the guard, and the path must remain represented across the rule's instantiations. For the binder whose guard would disappear, use bounded head reduction on its instantiated type. Require a visible, fully applied data inductive with its full constructor inventory and regular representation at these parameters. A transparent alias of such a type qualifies. An opaque constant, abstract module field or unresolved type variable retains its guard. Check this in the accessible declarations independently of premise selection. Do not require stability of unrelated slots or of the unchanged consequent. For example, a retained `nat` index in atomic `HasType(v, vec(A,i))` qualifies for omission of `Nat(i)` even if a `vcons` payload of type `A` varies in representation. Stop at a missing telescope, unknown mask, collapsed carrier, partial application, lifted or function head, or expanded enum/equality antecedent. If unsure, keep the guard. Never remove the subject/family premise, a propositional premise, a constructor payload or a consequent guard. Push even a skipped binder on the translation context. No global rewrite of `mk_guards`.

`Unset Hammer InversionGuardOmission` disables this heuristic. `Set Hammer ClosureGuards`, enabled lambda guards, or disabled dependent translation take precedence and suppress it. Preserve the corresponding existing inversion paths, including the treatment of proof subjects. Compare enabled/disabled dumps with the same premises; when only omission changes, the family has the same inverse ID and no extra record.

This is a **deliberate ATP heuristic**. A retained argument position alone gives no first-order entailment of its type guard. On a sealed primitive record, Rocq proves a function equality by conversion, but its lifted lambda loses all occurrences of the input through proof erasure. Omitting the abstract carrier guard then makes the selected axioms inconsistent. Keeping that guard restores a countermodel. The visible-data condition addresses this case and leaves the measured natural-number inversions eligible. General model preservation remains open. Document the opt-out for unreconstructible successes. [Axiom-free example and ATP controls](evidence/erased-eta/README.md) · [Natural-number replays](evidence/replacement/README.md)

**Stage 2T (default on):** add `Hammer ConstructorTyping`, backed by `ref true`. In `add_typing_axiom`, for a constructor (`Coq_typing.is_constructor`) of an inductive outside `Prop`/`SProp` whose declared type is a product, emit `$_typeof_<c>` as the conjunction of the existing membership (`make_guard [] ty (Const c)`) and the applied form `type_to_guard [] (refresh_bvars ty) (Const c)`. This is the construction the erasable-content branch already uses (`coq_transl.ml:3077–3101`); do not emit it twice where that branch applies.

* The applied form keeps every field guard and proof payload as an antecedent and concludes membership of the saturated constructor term: `∀x. Nat(x) → Nat(S(x))`, `∀A n x u. Type(A) → Nat(n) → G(x,A) → M(u, vec A n) → M(vcons(A,n,x,u), vec A (S n))`. It is the constructor's type, translated directly, so it needs no further argument and no check that a lifted typing or unfolding axiom is delivered.
* The axiom keeps its one name, so owners, hints and minimization are unchanged. The lifted membership stays: a premise quantifying over a function is still instantiated through it.
* A predicate's constructor is already emitted in direct form by `prop_to_formula`; nothing changes there.
* Atomic field guards and atomic result membership give one applied Horn clause. Proof premises such as `¬P(n)` can produce two positive literals, and compound guards can produce several clauses. Count actual clauses, non-Horn clauses, literals and Skolem symbols, including on unindexed problems (§7).

Tests for both stages: on/off/on in one process; the `ClosureGuards` override; `ev`, `fin`, `vec`, erased payload slots and mixed-arity negative cases. Use the sealed-record fixture as a regression. At default settings and with omission disabled, require its guarded inverse and a countermodel on the same selected premises. Also check a transparent alias of `nat` and a family with one abstract and one natural-number index. Only the natural-number guard is eligible in the latter. In one mixed-instantiation fixture, require omission of the stable antecedent index guard, preservation of the original constructor consequent, and rejection of a specialization that assumes a variable payload spine is uniform. For 2T assert both conjuncts of `$_typeof_S` and of a dependent constructor, the unchanged axiom name, and no duplicate for a constructor with erasable content.

## 3. Declaration analysis, root simplification and patterns (§§9.2, 9.4, 9.7, 10.4)

### 3.1 Reading index terms (Stage 3I, default on)

Today a constructor's result type is evaluated to normal form, and a stuck named fixpoint comes back as an anonymous `Fix`, which is then lifted under a fresh symbol. [Measured](evidence/index-terms/README.md): `st : stepv (n * m) (S n + m)` has the constructor axiom `stepv(mul(n,m), add(S(n),m))` and the inverse `i = $_fix_600(i,j,n,m) ∧ j = S($_fix_516(i,j,n,m))`. Introduction and elimination share no function symbol, and every pattern rule and local fact would copy the unusable equations. The evaluation is also unbounded: `fam_p (Nat.pow 2 9)` gets a 30 KB inverse holding a 512-successor numeral twice.

Add `Hammer IndexTerms` (`ref true`) and one reader in `coq_erasure.ml`, used by every consumer of a constructor's result indices.

1. **Split syntactically.** Refresh the declared constructor type's binders once (`refresh_bvars`), then peel its `Prod`/`Let` telescope without evaluating it. Fording relies on globally fresh binders, and one refresh keeps the legacy name shape `var_<n>_<name>_<id>` that an existing shape assertion pins; refreshing each peeled binder again does not. If what remains is not an application of the constructor's own inductive, use the legacy `destruct_type_app` for that constructor.
2. **Expose heads, keep stuck terms as written.** For each informative result index `t`, compute `expose t`: head-reduce a copy with `budgeted_whnf`.
   * A variable: return it (so `id n` still reads as the bare field `n`).
   * A saturated constructor application: keep the head; apply `expose` to its informative, non-parameter arguments; keep parameters and proof arguments as written.
   * Anything else: return `t` unchanged, as the declaration wrote it.

   Results: `n + m` ↦ `add(n,m)`; `S n + m` ↦ `S(add(n,m))`; `length (x :: l)` ↦ `S(length(l))`; `double n` with a non-recursive `double` ↦ `double(n)`. A sort-typed or propositional index position is not exposed.
3. **Refold named fixpoints.** In `Coqterms.whnf_head`, carry with the head the folded term it came from: the constant a δ-step unfolded, applied to the arguments β has consumed since. When that head is a `Fix` block (directly, or under `λ x̄` as for `length`, `app`, `map`), the unfolding of its component substitutes the folded term for its own name instead of the block. Another component of a mutual block is bound to its sibling constant on the same consumed arguments where Stage 3M finds one (§3.5), and stays a block otherwise. Without this, one unfolding step turns the recursive call into an anonymous `Fix` again. Return a **stuck elimination** folded: a `Fix` or `Case` that cannot fire, or an under-applied abstraction. Return any other head (a variable, a constructor, a sort) as it is; folding those would turn the bare field of `id n` back into `id(nat,n)`. The existing callers (`saturated_occurrence`, `rigid_clash`) read only heads, so their verdicts do not change; pin that with the existing rigid-clash fixtures.
4. **Fuel and fallback.** `opt_whnf_budget` per head reduction and 256 exposed nodes per pattern. On exhaustion of either the whole pattern is returned as written, never a half-exposed term. Likewise, if the exposed pattern contains an anonymous `Fix` or `Case` that the written pattern does not (a mutual-block component with no sibling constant, a fixpoint hidden behind another definition), discard the exposure and return the written pattern. Exposure therefore never introduces a lift the declaration did not have.

**Consumers.** `constructor_index_data` (classification, fording, enum/subset guard equations and the case path), `mk_inversion` and `mk_prop_inversion` all call the reader, so guard and case paths keep agreeing by construction. A bare-variable pattern for fording is exactly an exposed field variable. Obtain constructor arity and formals from the declaration without normalizing its result to inspect its head. The reader returns the written and exposed indices from the same telescope. Keep the written result in the constructor's source type for introduction, including predicate statements and applied typing. Matching and inversion use the exposed view. Existing enum/subset guard and case construction share the same fording decisions.

**Not changed.** Field types and occurrence indices stay as written: a membership atom elsewhere keeps the index its source has, and the ATP needs the function's equations to bring `vec A (2 + n)` to a pattern. Local facts cover goal hypotheses, because the matcher exposes the actual index (§4). A `fix` or `match` that the source itself wrote anonymously is still lifted. The dead context arguments of such lifts (same evidence) are a separate defect and are left alone here.

**Prototype result.** A [prototype](evidence/index-terms/README.md) of steps 1–4 and of the consumers was run on twelve fixtures. Each behaves as specified above: stuck and partially reducing fixpoints keep their names, `id n` is still the forded field, and the mutual-block, hidden-fixpoint and exposure-limit fallbacks return the written term. No anonymous lift remains, and the inverse and the constructor axiom agree in every fixture. With the reader on, `make quicktest` and `make test-extraction` pass, and none of the 631 axiom lines in twelve existing translation test files changes. The stuck-elimination rule of step 3 and the single refresh of step 1 are corrections the prototype forced. An enum's constructor axiom changes as well: for `mkid : fam_id (id n)` it goes from `mkid(n) = mkid(id(nat,n))` to the trivial `mkid(n) = mkid(n)`. Not covered by the prototype: the `Hammer` option and on/off/on in one process, the restriction to informative positions, classification changes beyond the existing fixtures, and translation time. The mutual-block fallback of that prototype is what Stage 3M removes for blocks whose components are constants; §3.5 has the combined result.

Tests: take `evidence/index-terms/Reader.v` as the fixture set, asserting the exposed index in inversion and the written form in the introduction statement. Test `good : ∀ k, Good (1 + k)` against a goal at that written index with just local typing and `good`, including after minimization. Separately test elimination at the exposed index. Stress a constructor-valued index whose own result contains a large closed computation. It covers `app2`, `app3`, `joined` and `stepv`; `id n` still forded; a non-recursive definition kept by name; a `fun A => fix` function refolded with its parameter; and the three fallbacks. The mutual fixture `fam_m` is a `Fixpoint … with …` block, so it falls back only with `MutualFixpoints` off. With it on the expected reading is `S(f2(n))`, as for `fam_t` in §3.5; assert both. Add on/off/on in one process. Run the whole extraction shape suite under both settings and list every family whose classification differs; each difference is reviewed, not assumed.

### 3.2 Matching

One bounded structural matcher, shared by root simplification, the cover and local facts. It is not a general inference engine.

```ocaml
type outcome =
  | Clash
  | Match of (string * coqterm) list      (* solved field := term, in solving order *)
           * (coqterm * coqterm) list     (* residual: target index = pattern *)
(* The string list names the local equality hypotheses used, in either outcome. *)
val match_indices :
  ctx -> local_eqs:(string * coqterm * coqterm) list -> mask:bool list ->
  targets:coqterm list -> fields:(string * coqterm) list -> patterns:coqterm list ->
  outcome * string list
```

The fields are fresh unknowns; the targets are rigid terms in the caller's context. Walk the informative positions left to right.

* **Identity.** A pattern syntactically equal to its target is deleted.
* **Bare field.** A pattern that is an unsolved field `y` solves `y := target` when the field type after preceding solutions and the target type are definitionally equal under bounded conversion and the erased slots agree. An earlier residual equation supplies no conversion proof. If compatibility is unknown, keep the witness, its guard and the residual equality between the independently translated indices. If the required representation is unavailable, decline the optional specialization. Substitute a checked solution throughout: later patterns, earlier residuals, dependent field types, proof payloads and the constructor spine. For a repeated pattern `(n,n)` at `(i,j)`, solve `n := i` once and retain `j = i`; a failed occurs or scope check leaves a residual, not a clash.
* **Constructor against constructor.** If both sides are saturated applications of constructors of one data inductive and the representation conditions below hold: distinct constructors give `Clash`; equal constructors recurse on the informative, non-parameter arguments, skipping proofs. Parameters must coincide after substitution, or be identified by a recorded local equality; otherwise keep the whole equation as a residual. Never infer parameter equality by injectivity.
* **Rigid variable against constructor.** The residual `k = d(…)` is what demands a split at a declaration node. At a hypothesis, an unconditional equality `e : k = u` (or `u = k`) among the hypotheses with `u` constructor-headed lets matching continue at `u`, and `e` is recorded. Do not use equalities under implications, disjunctions or existentials, or a propositional equivalence as a term equality.
* **Otherwise** keep `target = pattern` as a residual. An unresolved comparison is never an impossible branch.

**Representation conditions** for the constructor step, all read from `Defhash` and the instantiated telescopes:

* the inductive is outside `Prop`/`SProp`, and every one of its constructor telescopes is available;
* both applications are saturated;
* its class at these parameters is not `CSubset`, `CPropSingleton` or `CEmpty` (a collapsed carrier or a proof is not a rigid head);
* the proof/data mask of the compared constructor's fields is determined at these parameters. A field whose informativeness depends on a parameter variable leaves the equation as a residual.

These are the conditions under which `add_injection_axioms` and `add_discrim_axioms` state the facts used. Whether those axioms were selected into the slice is not consulted (§1). Do not use an emitted equation at one representation to rewrite another: `ds(A,x,n)` need not be the term produced at a proof-valued instance.

### 3.3 Root simplification and branches

**Stage 3R:** at the root the targets are the index formals, so only the identity and bare-field steps apply. Solving a bare field is an equivalence, `∃y.(y=t ∧ F(y)) ↔ F(t)`, so the generic inverse is rewritten in place, not supplemented. For `packet`, `i=n` changes `P(n)` to `P(i)` and `pack(n,x,y)` to `pack(i,x,y)`, and the solved field contributes `Nat(i)`. Use only the result-index equations this translation mode produces: do not synthesize missing precise-inversion conjuncts or turn a baseline-skipped inverse into a negative rule.

**Building an alternative.** Bind the unsolved informative fields in dependency order. Conjoin their guards at the instantiated types (a solved field at its solution), the translated proof payloads, the residual index equations and, for data, the constructor equation with every retained slot filled. The same witnesses serve all conjuncts. Exhaustive case analysis on the generic disjunction justifies keeping only the surviving alternatives. Zero survivors after genuine clashes gives the negated family atom under the rule's remaining antecedent guards. A conjunct shared by every survivor may move outside the disjunction only if no unsolved witness escapes.

### 3.4 Pattern rules (Stage 4)

**Scope.** An inductive whose declaration yields a generic inverse (every constructor telescope available, not skipped as a declaration-level subset) and that has at least one informative index position whose informativeness is fixed by the declaration: regular data families, and `Prop`-sorted indexed predicates under `opt_prop_inversion_axioms`. Enums, subsets and empty types are out of scope; their guards are already expanded.

**Cover.** A node is a tuple of index patterns over distinct variables; the root is the tuple of index formals. At a node, match every constructor (§3.2). A survivor demands a split of a node variable `k` when its residuals contain `k = d(…)`. Split the leftmost demanded variable, breadth-first, into one child per constructor of `k`'s type, with fresh variables typed by that constructor's telescope. Split only on a non-indexed data inductive with every constructor available. Split only stable data positions. A mixed type/term index tuple can specialize a natural-number position while retaining equations on its type position. A family with only type indices keeps its generic inverse. Stop at a node when nothing demands a split or a bound of §5 is reached. Assign ordinals to leaves in breadth-first order, before any filtering.

**Emission.** A non-root leaf gets a rule exactly when all of the following hold.

* It simplifies: against the generic inverse instantiated at the leaf's pattern, at least one constructor is eliminated or one field solved.
* It says something: not a single survivor whose branch has no conjunct left (`ev(O)`).
* Use one decreasing measure on every recursive edge of a mutual inductive block. For each consequent family atom in that block, the total tree size of its retained index tuple must be strictly smaller than the antecedent's for every substitution. Check syntactically by counting nodes with variables of size one and requiring that no variable's occurrence count increases. A recursive index with a new witness fails this check. The same measure applies across different split positions and family arities. Skip the recursive pattern rule if the check fails.
* It fits the bounds of §5.

Each rule specializes the generic inverse at its own pattern; there is no claim that the patterns cover the untyped domain, so omitting a leaf is always safe.

**Shape and guards.** A rule quantifies over the parameters, the pattern's variables and, for data, the subject:

```text
∀ p k̄ [w].  K  →  A(p, π̄)  →  ⋁ surviving branches        (zero survivors: K → ¬A(p, π̄))
```

`K` holds guards of the **quantified variables at their own types**, after omission by Stage 2H (a variable reached through retained constructors of the pattern is covered). A retained guard is therefore `Nat(k)`, never `Nat(S(S(k)))`: it is the form every other closed axiom has, the compound guard follows from it by constructor typing, and the design measured the compound form as proving nothing at depth 2. Drop a consequent guard that is identical to a retained antecedent guard.

Name the rule `$_inversion_<family>$<ordinal>`. Cache the cover with the declaration. At `S(S(k))` the two `ev` branches reduce by `S`/`O` disjointness and twice by `S` injectivity; at `S(0)` both clash, giving `¬ev(S(0))`. Predicate and data rules have separate switches; implement and measure predicates first.

**Census.** The cover classifies every inductive it sees. Log per corpus: families with at least one non-root leaf, leaf and survivor counts, rules emitted and omitted by reason, hypotheses admitting a local fact, and guards eligible for omission. Produce it as soon as the cover exists; it says how much stages 4 and 5 are each worth before they are tuned.

### 3.5 Mutual fixpoint components (Stage 3M, default on)

A non-mutual named fixpoint is already translated into recursive equations over its own name: `add(O,m) = m`, `add(S(n),m) = S(add(n,m))`. A mutual block is not. `fix_lifting` gives the selected component the definition's name and every other component a fresh symbol, and lifts all bodies into the current bundle. [Measured](evidence/mutual-fixpoints/README.md) for `Fixpoint even … with odd …`: `even`'s bundle states `even(S(x)) = $_fix_1_1_odd(x)` with its own equations for `$_fix_1_1_odd`, and `odd`'s bundle does the same with `$_fix_19_0_even`.

* **The components are not connected.** `even(S(x)) = odd(x)` is not derivable from both bundles together without induction.
* **The equations are repeated.** With every component of an `n`-component block selected, the problem holds `n` copies of each component's equations over `n(n−1)` fresh symbols: 18 equations and 6 fresh symbols for a three-component block, against 6 and 0.
* **The reader has no name to refold.** This is the mutual fallback of §3.1.

Add `Hammer MutualFixpoints` (`ref true`).

1. **Find the siblings of a definition.** For a constant `c` whose stored value is `λ x̄. Fix(k, B)` with at least two components (`x̄` may be empty), the sibling at component `j ≠ k` is a constant `s` whose stored value is `λ x̄. Fix(j, B)`: the same abstractions and the same block, at another component.
   * The candidate is the constant in `c`'s module named after the component's binder, which is how `Fixpoint … with …` declares it. This lookup forces at most one definition per component and needs no index over `Defhash`.
   * The candidate is accepted only by the comparison above. It is syntactic: `adjust_varnames` names binders by de Bruijn level, so equal blocks are equal terms. If that naming ever changes, compare up to α.
   * A component with no accepted candidate keeps the existing path. So does a component of propositional type. Nothing is assumed from a name: a block written inside one `Definition`, or a binder that happens to be named like an unrelated constant, is left as it is today.
   * Put the function in `coq_erasure.ml`, cached with the other declaration caches and cleared with them. It is a function of the declarations alone.
2. **Name them in the owner's bundle.** In `fix_lifting`, when the block is the value of the definition being translated, substitute `s x̄` for the sibling's binder and do not lift that component's body. The owner's bundle then holds only its own equations, over its own name and its siblings': `even(O) = true`, `even(S(x)) = odd(x)`. A nested or anonymous `Fix`, and a `Fix` under free variables, take the existing path.
3. **Deliver the block together.** In `get_axioms`, add the bundles of all siblings of every selected definition, then take the case dependencies of the selected definitions and of those siblings, one level as today. Every sibling of the block is added, not only the ones a body calls, so no transitive closure is needed and a problem without a mutual block is untouched. Do not record siblings in the case-dependency table and close it transitively: that gives the same output on the fixtures but can add theory to problems that have no mutual block.
4. **Refold in the reader.** In `Coqterms.whnf_head`, when a block is unfolded and the folded term carried with the head is `c ā` with `|ā| = |x̄|`, bind component `j` to `s ā`. `tsize (node k f)` then reads as `S(fsize(f))` and `c0 (S (S n))` as `S(S(c2(n)))`, where the reader alone returned the written term.

**Basis.** `∀ x. even (S x) = odd x` holds in Rocq by conversion, since `odd` unfolds to the same block. The equation is therefore the translation of a statement provable from the declarations (§1). The fresh-symbol form stated it about a symbol that nothing identified with `odd`. Each component's bundle is a function of the declarations and the option, and so is the set of bundles delivered with it; neither consults the selected premises.

**Reconstruction and minimization.** A proof step through a sibling's equation now cites `$_def_<s>$…`. `get_defs` already turns that into the definition `s`, so reconstruction receives `s` among the definitions to unfold, and `get_atp_deps` keeps it for the minimized problem, where step 3 delivers its block again. The fresh-symbol axioms named no Rocq object. Nothing in PLAN-operations changes.

**Cost.** With one component selected the equations are the same in number and the problem grows by one typing axiom per sibling (3,499 → 3,861 bytes for `even` alone). With several selected it shrinks. No bound is needed: the work is one comparison per component.

**Prototype result.** A [prototype](evidence/mutual-fixpoints/README.md) of steps 1–4 gives the equations above for two- and three-component blocks, components over mutual inductives, a block under a section variable, a block in a module and one with parameters bound inside the block. It keeps the fresh symbol for a block inside one `Definition` and rejects a candidate that only shares a name. Selecting one component delivers the whole block, including the theory of an inductive that only a sibling inspects. With the reader, reduction refolds through one sibling, through two, and through a sibling and back. `make quicktest` passes. `make test-extraction` passes once four assertions of `tests/plugin/check-extraction-transl.sh` that pin the fresh-symbol shape are replaced; in twelve existing translation test files only that `even`/`odd` fixture changes, and 625 other axiom lines are identical. Not covered: the `Hammer` option and on/off/on in one process, cofixpoint blocks, a component of propositional type, translation time, and prover runs.

Tests: take `evidence/mutual-fixpoints/Mutual.v` as the fixture set. Assert, for each block, the equation naming each sibling and the absence of a fresh symbol; the two negative fixtures; the delivered closure of one selected component, by axiom name; and the three reader fixtures. Add a cofixpoint block, a block with a proof-valued component, and on/off/on in one process. Replace the four pinned assertions by the new shape, and keep the old ones under `Unset Hammer MutualFixpoints`. Feed a core that cites only `$_def_<s>$…` of an unselected sibling to the minimizer's selector and writer, and require both components' equations in the new problem. Log, per corpus, the mutual blocks seen and their components with and without a sibling constant.

## 4. Local specification facts (§9.3)

**Placement.** `Provers.prepare_atp` registers the hypothesis names, in Rocq context order, with the translator after `reinit` (`cleanup` clears the registration; the `Hammer_transl`/`Hammer_dump` paths register them too). `add_def_axioms` for a registered name emits its existing axiom and then its local fact. The fact therefore lives in the hypothesis's own bundle and is present in every slice and in the minimized problem, since every problem includes all hypotheses.

**Admission.** A local assumption `h` (not a local definition, not a global) whose type, after bounded head reduction, is a saturated `I p ū` where:

* `I` is a regular data family at these parameters, or a `Prop`-sorted predicate with an inversion (not `eq`, not a connective lowered by `Coq_convert`);
* every constructor telescope of `I` is in `Defhash`, and the informativeness mask of this occurrence is determined;
* a family with type indices also has a stable term index to specialize, and its representation at this occurrence passes the checks above. Expanded subsets, enums and empty types already carry the specification in their typing axiom.

Whether `I`'s declaration was selected as a premise is not consulted. Expose the actual indices with the reader of §3.1 and match every constructor, with the unconditional equalities among the hypotheses available.

**The fact** is closed and unconditional, like `$_typeof_h` itself: it states a consequence of inverting `h` in the goal context, where the actual indices are well typed. It carries no antecedent guard under any guard policy.

* Emit one full fact when at most two constructors survive and a constructor clashed, the family has one constructor, or matching the actual indices solved a field or discharged a nontrivial residual index equation. Compare with the generic branches at the same indices before root simplification and ignore syntactic identities. The result is `⋁ ∃ unsolved fields. branch[w := h]`, with any shared witness-independent conjunct hoisted. No survivor gives `$false`.
* Otherwise, for a nonempty survivor set, emit just the nontrivial conjuncts that mention no unsolved field and occur in every survivor, if any. **Not both records.**
* Keep field guards in the consequent. Drop one only when it is syntactically the typing axiom of the same context variable.
* Deduplicate among local facts only, by canonical form (`Hashing.canonical`): of identical facts from proof hypotheses, the first in context order is emitted. Never merge distinct data subjects or their witnesses.

A ground fact avoids repeated instantiation and gives ground witnesses where a pattern rule gives Skolem functions, so compare facts alone, pattern rules alone and both (§7).

**Chains.** Chain only while exactly one constructor survives and a recursive field has the same parameters and satisfies the common strict decrease of §3.4. Attach the extracted information under the same existentials while retaining the field atom. A terminal two-survivor fact ends descent. Share the eight-layer budget across sibling fields; on cutoff leave the remaining fields unexpanded. Instantiation under each witness and conjunction introduction justify the finite chain without a new induction or choice axiom.

**Names and owners.** Name the fact `$_hinv_<h>$<family>`, then `$<e>` per local equality used, sorted. Record every equality used in **any** constructor trial, including eliminated branches and deeper layers. These names are all that reconstruction and minimization need (PLAN-operations S0.1): owner `h`, each `e`, and the inversion hint `<family>`. Never use the conjecture to justify a fact.

Tests: `h : packet i` yields `P(i)` with its constructor equation and shared witnesses in one fact; a canonical-form goal, fields read in a hypothesis, a closed depth-2 index, a dependent pair, `h : fin (S n)` where both constructors survive and both predecessor fields are solved, an impossible fiber, a stuck residual, a computed index (`h : app3 (S n + m)`), a hypothesis needing a local equality, common-only fallback, two versus sixteen inhabitants. Controls with no fact: `n : nat`, `l : list A`. Require the same canonical local fact and owners across slices of different sizes, in the minimized problem, and with and without the family's declaration among the premises; with omission on and off; under `ClosureGuards`.

## 5. Bounds and failure behavior (§9.5)

Every bound is local. Total optional output is then linear in the number of selected families and of hypotheses, and no rule's presence depends on another declaration.

| Bound | Initial value | Scope |
|---|---|---|
| Split depth along one index path | 2 constructor layers | family |
| Size of a family's pattern rules | 4 × its generic inverse, in formula/term tree nodes | family |
| Estimated clauses of a family's pattern rules | 4 × the estimate for its generic inverse | family |
| Cover work | 16,384 visited term nodes | family |
| Survivors in a full local fact | 2 | hypothesis |
| Chain layers | 8, shared across sibling fields | hypothesis |
| Local-fact work and size | 4,096 visited and 4,096 materialized nodes | hypothesis |
| Estimated clauses and literal occurrences of a local fact, including chains and side axioms | 4,096 each initially, with saturation before overflow | hypothesis |
| Reader fuel | `opt_whnf_budget` per head reduction, 256 exposed nodes per pattern | pattern |
| Guard-expansion symbols (Stage R) | twice the largest guard expansion among the existing extraction fixtures (`tests/plugin/EXPECTED-extraction.md`) | declaration |

**No leaf-count cap.** Where an index separates the constructors, each constructor survives in one leaf, so all leaf rules together are about the size of the generic inverse whatever the number of leaves. A cap of twelve would stop exactly the wide typing and step judgments whose generic inverse is the worst clause set. The size and clause allowances bound the other case, where constructors survive in many leaves.

**Applying the family bounds.** A split is atomic. Walk the cover breadth-first; admit a split only if the rules of all its children fit the family's remaining size and clause allowances, else the node stays a leaf. The walk order is the ordinal order, so the result is a function of the declaration. Estimate clauses on the negation-normal matrix: 1 per literal, sum at conjunctions, multiply at disjunctions, ignoring quantifier prefixes; saturate before overflow; skip a rule whose estimate is unknown. Use the same estimate for local facts and include literal occurrences: conjunction adds the counts and disjoining matrices with clause/literal counts `(c,L)` and `(d,M)` gives `(c·d,d·L+c·M)`. Calibrate against offline clausification. If a local candidate exceeds its limit, use the common witness-independent conjuncts or retain the last affordable chain layer.

**Failure.** Build each candidate inside `speculate_translation` and commit only a complete formula, so a rejected candidate leaves no lift or side axiom. Charge work, including failed candidates and copied payloads, before allocating. A cutoff skips optional output for that declaration or hypothesis only. It never deletes an unresolved alternative, changes a subset's representation, or emits a partial formula. The generic inverse does not compete for any allowance. Test with deliberately small limits, and compare admitted IDs and formulas under cold and warm caches and permuted declaration discovery.

**Stage R: bounded guard expansion (not optional).** Mandatory expansion can grow before any optional rule runs: an acyclic chain with two proof payloads over its predecessor doubles a tag per layer, and a cyclic enum's output changes with the OCaml stack limit ([measurements](evidence/baseline/README.md)). New rules translate payloads through the same path, so bound it first.

* Before any of a declaration's axioms, constructor terms or match equations is emitted, walk its guard expansion symbolically through the carrier, the payloads (including proof quantifiers and logical inductives) and nested field types, with an active-family set and the symbol budget above.
* Classify all members of a cyclic guard-dependency component as regular, whichever member the walk enters first. On budget exhaustion use the regular representation for the declaration and parameter class whose expansion failed: atomic membership at every guard, ordinary constructors in terms, typing, matches and structural axioms. A tagged family keeps its constructor tags.
* The verdict is a function of the declaration and the classifier's parameter class. It never depends on an occurrence, on the selected premises or on the stack. No boxing or atomic fallback at one occurrence.

Tests: the inhabited cyclic enum at different OCaml stack limits must give bounded output of the same shape; test a two-family cycle in both discovery orders and a predicate parameter instantiated with a refinement; the two-payload chain must stop doubling; an unsafe subset candidate used in one problem as a construction, a partial application and a match must agree on its ordinary constructor. On a mandatory timeout publish no ATP problem, not a partial theory. Worker isolation is separate reliability work.

## 6. Implementation order and verification

1. Freeze the historical reference and land the reproduced owner-retention, `ContradictoryAxioms` and CVC4 time-unit fixes per [the operational plan](PLAN-operations.md). Test actual core decoding, clearing and minimized output, not just human-readable logs. Evaluate indexed-data `dep: on` routing and directed inversion separately (S0.3, S0.5). A contradictory status permits reconstruction, never closes a Rocq goal on its own.
2. Stages 2H and 2T in the existing translation path, with the tests of §2. Use the [exact replacement replay](evidence/replacement/README.md) as a pre-implementation reference for 2H: two repeatable E wins on the restricted suite, both reconstructed with native labels. This is not a held-out result. Use `Hammer_transl` and final `Hammer_dump` files for shape assertions. Check guards, record counts, arities and the unchanged conjecture. Run the sealed-record countermodel and the two native positive replays with the implemented default.
3. Stage 3M with the tests of §3.5, then Stage 3I, the reader, with the tests of §3.1, then Stage R with the tests of §5. Start from `evidence/mutual-fixpoints/reader-with-siblings.patch`, which holds both prototypes. It passes the existing suites with the four pinned assertions replaced, but it is a test vehicle (environment-variable switches, every position exposed, no check for the constructor's own inductive, no cache for the sibling lookup).
4. Unit-test the matcher and scope handling: repeated indices, stuck heads, unknown slots, solved-field guards, a mixed proof/data instantiation, the same index terms in two scopes of which one supplies the parameter equality. Then Stage 3R, the cover with its census, predicate pattern rules, data pattern rules, local facts and chains.
5. For every rule kind, assert the invariance of §1: compare each family's rule IDs and canonical formulas with and without an unrelated extra premise, in slices of different sizes and in the actual minimized problem; `ev`'s rules are present whether or not `nat` is among the premises. Assert one generic inverse and one membership fact per inhabitant whatever the number of inhabitants. Force cutoffs after a partial branch and after an admissible one-layer fact. Check no malformed or duplicate axiom reaches the ATP.
6. Run reconstruction on the original goals, with `Qed` and `Print Assumptions` for representative wins, from cores that cite only a pattern rule or only a local fact. Replay a chained local fact that needs two successive inversions and an index equality. Check the retained hypotheses, the printed tactic in a fresh proof, and its assumptions. Keep existing shape tests plus the new fixtures in the Make and Dune dependency lists. Verify with `just check`, `make test-extraction` for translation changes, and `just check-extra` for final defaults. No change to `CHANGES.md` or the `check` recipe.

## 7. Evaluation and release policy (§§9.6, 10–12)

**Arms**, all on one revision, identical premises and budgets; the actual `ba29cd0` build is a separate historical reference.

| Arm | Switches on |
|---|---|
| `base` | none |
| `names` | `MutualFixpoints` |
| `terms` | `MutualFixpoints`, `IndexTerms` |
| `sound` | `terms` plus `ConstructorTyping` |
| `omit` | `terms` plus `InversionGuardOmission` |
| `core` | `terms` plus `ConstructorTyping` and `InversionGuardOmission` — the configuration that lands on |
| `core + X` | `core` plus one of: `InversionSimplification`; predicate pattern rules; data pattern rules; local facts; pattern rules and local facts together |

`core` is judged against `base`. The other four isolate the default-on switches: sibling naming is `names` against `base`, the reader is `terms` against `names`, constructor typing is `core` against `omit`, and omission is `core` against `sound`. `names` differs from `base` only where a mutual block is in the problem, so most of its cells tie by bytes and cost nothing to run. Each optional stage is judged against `core`. Report every `X` over `sound` as well, so the value of omission once sound typing is present is known; the default-on policy of §2 does not depend on that number. Freeze tuning and held-out lists by development before tuning. Record translation time, FOF size, clauses and literals, fresh symbols and arities, ATP statuses and cores, reconstruction attempts, elapsed time and proof assumptions.

**Primary endpoint, including for release: at least one replay reconstructed.** Freeze the common goal IDs `(corpus, relative problem)` and allowed cells (premise selector, count, prover, budgets) before either arm runs. For each arm **within each round**, count a goal once if any eligible output from its allowed cells reconstructs that Rocq goal. Divide by **all frozen goals**, not just ATP successes or attempted replays. Keep no-ops, resource cutoffs, ATP timeouts and failed reconstructions in the denominator. Report extra/unpaired goals separately. Rerun infrastructure-missing cells or mark the comparison incomplete. Keep attempt-level rates and statuses as diagnostics; a union across repetitions is not a round score. This is the existing offline evaluation, not a prediction of which core interactive Hammer selects. Do not change live first-success selection, preemption or retries, try other cores in live calls, shortcut ATP selection, or require a separate live-portfolio benchmark for acceptance.

**Ties by bytes, and the affected subset.** Hash each cell's problem file in both arms. Reuse ATP results for byte-identical inputs at identical prover settings within a paired round and keep those cells in the denominator. Measure translation time in each arm, and replay the same core in each arm whenever the reconstruction path differs. Report the endpoint on all frozen goals and, as the main diagnostic, on the **affected subset**: goals with at least one cell whose problem bytes differ. A change confined to indexed families is otherwise diluted to noise. Report affected goals whose context or conjecture mentions an indexed family separately from those changed only by `ConstructorTyping` or only by `MutualFixpoints`.

**Decision rule.** Use three paired rounds with rotating order. A stable gain is a goal reconstructed in 3/3 candidate rounds and 0/3 control rounds; a stable loss is the reverse. Re-run decision-relevant intermittent differences for one additional three-round block; unresolved mixed evidence is not a win. Adopt a change when stable gains exceed stable losses against its control **and** every stable loss has been inspected. A loss traced to a systematic cause (a rule lost, a malformed or oversized formula, a representation mismatch) blocks until fixed or until its switch stays off. A loss that is search perturbation on a logically stronger or equal problem is recorded and counted, not blocking: any change to problem text moves some proofs across the time limit, and a zero-loss rule would reject every real change. Alternatively adopt on a repeatable cost reduction at unchanged coverage: compare aggregate capped time over **all scheduled cells**, including translation, ATP and attempted replay, charge a failed-to-produce problem its full cell budget, and require a reduction in every paired round. No ATP-only win offsets a lost reconstruction. Never claim the grid measures the live win rate.

**Search-cost diagnostics.** On an unindexed recursive family, vectors with ground and symbolic lengths, and a problem where a pattern rule is present and the generic inverse fires anyway, record timeout changes and, where a backend exposes them, generated term depth and instantiation or inference counts. The generic inverse, a pattern rule and a local fact each introduce their own witnesses for the same fields of one value, linked only through constructor injectivity. Count the Skolem symbols per value and compare facts alone, rules alone and both on the same goals. If the duplicate witnesses cost solves, the projection alternative the design deferred (§9.8) is the remedy to evaluate; it is not planned.

**Consistency.** Keep frozen consistency lists, record every departure including `NORESULT`, and distinguish an impossible local hypothesis from global inconsistency. Investigate reproducible on-only refutations and unreconstructible ATP successes with the same selected premises and omission off. The axiom-free sealed record must retain its countermodel in both production arms. Keep the historical extensionality fixture as a diagnostic. Both use abstract carriers, so forcing omission there is a separate experiment outside the revised selector. Never count either false conjecture as a win. Investigate other failures on their actual proof dependencies. Because rules other than omission no longer need a derivation from the slice, run the consistency lists on `sound + X` for every `X` as well: a refutation there cannot be blamed on omission and blocks that stage. New unexplained hits, false positives outside the known limitation, or material reconstruction regressions block release until addressed. Canaries detect regressions; timeouts do not prove consistency.

## Review of the proposal at `db06a74`

**Fix constructor completeness before building the matcher.** Keep atomic membership for regular families, one generic inverse, constructor-local typing, and shared witnesses within an alternative. These choices give specialization a small target and preserve a fallback for symbolic fibers. The following findings affect which rules can safely or profitably be emitted.

### 1. A filtered constructor list already permits false inversions (§§1–3, 4)

At the reviewed revision the availability check was circular. `Coq_convert.to_coqdef` built `IndType`'s constructor list by scanning the following entries of the **filtered search results**. The `List.for_all Defhash.mem constrs` test therefore accepted the shortened list as exhaustive. This occurred with ordinary guards and no extensionality.

```coq
From Hammer Require Import Hammer.
Unset Elimination Schemes.
Inductive mark : nat -> Prop := seen : mark 0 | Hidden : mark 1.
Lemma genuine : mark 1. Proof. exact Hidden. Qed.
Add Search Blacklist "Hidden".
Set Hammer Predictions 1.
Goal mark 1 -> False.
Proof. intro h. hammer_dump "hole.p". Abort.
Lemma refute_goal : ~ (mark 1 -> False).
Proof. intro h. exact (h Hidden). Qed.
```

In a fresh process the final dump contained `Nat(i) → mark(i) → i = 0`, `genuine` and `h`. E reported `ContradictoryAxioms`. Rocq checked `refute_goal`. The proposed local matcher could go further and emit unconditional falsity from `h` even in a slice without the family's inverse.

The translator now obtains constructor identities in kernel order. Regression tests hide the first, last and all constructors, check the visible data branch equation, and restore a complete predicate inverse after removing the blacklist. Exercise the same incomplete inventory on the local-fact path when Stage 5 lands. [Conversion](../src/plugin/coq_convert.ml) · [Existing blacklist fixture](../tests/plugin/erasure_blacklist.v)

A separate fold in the same path computed every constructor pair and discarded its accumulated axioms. For `A | B | C` it emitted only `A ≠ B`. Accumulate all visible pairs when that is cheaper. For a large family, assign each constructor its kernel ordinal using unary predicates shared within the family. Its saturated image fixes each bit. Any two images disagree on at least one bit, and any collection of disjoint constructor images admits this interpretation. Guard each constructor's own arguments under the existing guard policy. Store the family owner in each axiom name so minimization can reproduce the same facts. For `byte` this takes 256 constructor facts and eight predicates, compared with 32,640 explicit disequalities. [Translation](../src/plugin/coq_transl.ml) · [Regression tests](../tests/plugin/erasure_blacklist.v)

### 2. Guard omission on an abstract index (§§2, 7)

The original sealed-singleton example uses functional and propositional extensionality. In a second example, a sealed primitive record carries a proof. Its eta equation is proved by `reflexivity`. Rocq reports `Closed under the global context` for the selected instance and for the negation of the test goal. Inside the lifted lambda, the input occurs only in an erased proof argument to `point`. Its defining equation therefore assigns the same result to every FOL input. The selected function equality and application bridges give `marked(X)` for every object. The original path test admitted the outer guard of `marked` because its index had a rigid monomorphic type.

On the actual `hammer [total hit marked]` input for `True = False`, Vampire gives a countermodel with the guard. Replacing only the inverse at the same name gives E `Theorem`. Removing the conjecture gives E `Unsatisfiable`. The omitted inverse forces every object to equal `point`, although the ordinary truth and falsity axioms require distinct objects. As a control, guarding the erased input in the three lifted lambda equations restores a countermodel even with the inverse guard omitted.

Keep omission **on by default**. Retain the abstract-carrier guard in §2. This costs one existing antecedent on that inverse and no extra formula. The two reconstructed E gains concern `Nat(i)` and remain eligible. [Axiom-free reproducer](evidence/erased-eta/README.md) · [Historical extensionality fixture](evidence/semantics/README.md) · [Positive replays](evidence/replacement/README.md)

### 3. Solving a dependent field needs a typed substitution contract (§3.2)

Take `B : nat → Type`, `R : ∀ i, B i → Prop`, and a constructor `∀ n (x : B (f n)), R (f n) x → J (f n) x`. At `h : J k y` the first comparison leaves `k = f n`. The bare-field rule then solves `x := y`. Rocq rejects `R (f n) y` because `y : B k`. The residual equality is in the branch, outside definitional conversion. Rocq can prove the desired `R k y` directly by a dependent match on `h`.

The first-order identity in §3.3 licenses substitution in an already translated formula. Applying the substitution to raw `coqterm` before deciding guards, erasure and arity needs an additional check. Require convertible field and target types after preceding solutions, handle transport explicitly, or retain the witness and residual equation. A transformation after erasure can instead use ordinary FOL substitution on known retained slots. Test a later index whose type depends on an earlier stuck index, including a type family with a proof-valued fiber. Similarly, a family with both a type index and a stable natural-number index can specialize the latter while retaining residual type equations. Report that coverage separately from purely type-indexed families.

### 4. The index reader can disconnect introduction from the conjecture (§3.1)

For `good : ∀ k, Good (1 + k)`, the written constructor statement matches the written goal `Good (1 + k)` directly. Exposing only the declaration gives `Nat(k) → Good(S k)`. In a three-record slice of an actual dump (constructor, local typing, conjecture), E proved the original. Replacing the constructor conclusion by the proposed exposed form gave Vampire `CounterSatisfiable`. This is an isolated slice comparison. The original full dump also selected addition equations.

Keep a written and an exposed view in the reader. Use the exposed one for matching. Preserve introduction at the written index, or apply the same bounded index normalization at corresponding family occurrences in goals and premises. Test both introduction and inversion with the computation equations withheld, including a minimized problem. Measure both choices before paying for duplicate axioms.

### 5. The proposed descent check admits a growing cycle (§3.4)

Consider mutual predicates with the following constructor premises and conclusions. Both declarations and the two-step inversion consequence compile in Rocq.

```text
Side x (S (S y)) → Up (S x) y
Up (S (S x)) y   → Side x (S y)
```

The specialized inverses give `Up(S x,y) → Side(x,S(S y)) → Up(S(S x),S y)`, suppressing natural-number guards. Each rule passes the proper-subterm test at its own split position. Repeating the pair increases both indices. A cap on emitted rules leaves this ATP inference chain unbounded. Require a common decreasing measure for recursive edges across the mutually recursive group, or conservatively skip recursive specializations without one. Keep the nonrecursive and empty-fiber rules. Exercise the pair with the actual extracted rules and record prover inferences or term depth.

### 6. The full local fact excludes a measured success (§4)

For `h : fin (S n)` both `F1` and `FS` survive, and each solves its predecessor field. The original admission condition rejected a full fact. The only common guard, `Nat(n)`, is already the typing of `n`. This loses exactly the constructor disjunction used in the g08 local-fact experiment. With the family outside the slice there may be no rule left to produce it.

For at most two survivors, allow a field solution or a strict reduction in residual equations/witnesses to qualify alongside constructor elimination. Compare with the instantiated generic branch before optional root simplification and discount tautologies or facts already present. Preserve the controls for an arbitrary natural number or list. Require the actual emitted g08 fact, a fixed-core `Qed`, and its size after clausification. [g08 local formula](evidence/clauses/proof/e5-g08.local.p)

### 7. Budget the clauses and the work that are actually generated (§§2, 3.1, 5)

* **Applied typing.** A constructor with fields `n : nat`, `¬P(n)` and two naturals can have a regular indexed result `D n`. Its new direct clause has both `P(n)` and `D(n,c(n,x,y))` positive. E clausification of that schema confirms it is non-Horn. Disjunctive antecedents can yield multiple clauses. Count non-Horn clauses, literals, Skolem arities and any new side axioms, and measure unrestricted 2T against a cheap atomic/Horn fragment.
* **Local facts.** Two surviving alternatives with `m` and `n` conjuncts cost up to `m × n` clauses by distributive CNF even though their tree size is linear. Backend naming can reduce that cost. Apply a saturating clause/literal estimate to local facts and chains as well as declaration patterns. On excess, retain the common consequence or the last affordable layer.
* **Reader work.** The combined prototype calls `get_type_app_target` and `destruct_type_app` while inspecting a constructor head. Both paths can normalize its entire declared result before the 256-node exposure limit helps. Use the packet metadata and the syntactic telescope for head, arity and fields. Budget substitutions and side axioms through guard expansion. Stress an index containing a constructor whose own result has a large computed index, and measure translation time and peak memory. [Prototype](evidence/mutual-fixpoints/reader-with-siblings.patch) · [Type destruction](../src/plugin/coq_typing.ml)
* **Guard expansion.** In a cycle through two families' proof payloads, an active-stack revisit identifies a different first repeated family depending on the entry point. Specify which families become regular before caching the verdict, for example by treating the cyclic component together. Test both discovery orders with construction, elimination and guard generation in the same problem. Include an instance whose carrier or predicate parameter itself expands to another refinement.

### 8. Test invariance and replay at their respective boundaries (§§1, 6–7 and Stage 0)

With 1 and 32 predictions on the same parity goal, the existing writer produced the same inverse ID with different fresh binder suffixes (`21/23` versus `11/13`). It also chooses predicate and arity encodings from the whole problem. Test stable rule IDs, owners and canonical formulas before final serialization, then test that references and bridges resolve in each final dump. Literal per-record byte equality across different slices would require a separate naming and writer change. Keep whole-file byte comparison for fixed-input regressions. [Final writer](../src/plugin/tptp_out.ml)

The fixed-core clearing tests should land early. Add a local-only core whose proof needs **two successive inversions and an index equality**. For a parity predicate, I checked that ordinary `hauto inv: evenish` proves `i = S⁴ k → evenish i → evenish k` with no axioms. Use that as a control for owner retention. The name of a chained fact identifies the outer hypothesis and family. Where replay struggles to rediscover the inner inversions, compare a bounded replay of the same descending field path in Rocq against ordinary reconstruction. Check the printed replacement tactic in a fresh proof, elapsed time and proof assumptions. Include held-out developments with computed indices, multiple constructors and quantified consumers. Identical ATP input permits reusing ATP output across arms, but translation time and changed reconstruction behavior still require measurement.

**Implementation priority.** The constructor inventory and discrimination repairs precede owner retention and the translation stages. Evaluate constructor typing, the index reader and local facts with default omission and the guarded controls in §7. Add declaration patterns once the dependent-substitution and recursion checks are in place. The current evidence supports particular ATP shortcuts and kernel-checked examples. Held-out end-to-end gains for the combined translation remain open.
