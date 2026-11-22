# A selected valid function equality can make omission inconsistent

Reproduce here with the installed workspace switch (`d9b96b8`, Rocq 9.2):

```sh
rocq c Sem.v && rocq c Dump.v && python3 check.py
```

`Sem.v` seals `unit` behind a module signature. Clients see a rigid `One.t : Set`, `k : One.t`, and a proved uniqueness theorem. The one-constructor predicate `marked : One.t -> Prop` holds exactly at `k`. Hence `marked = (fun _ : One.t => True)` by standard functional and propositional extensionality (`Print Assumptions total` in `compile.log`). No assumption about an ill-typed index is made in Rocq. Automatic elimination schemes are disabled for this example to keep its selected FOF theory small enough for finite-model checking. The local premise `marked = marked` is reflexive and serves only to cue selection; `Sem.total` is a **selected global**. `Dump.refute_goal` proves the negation of the tested goal *after* dumping it.

`base.p` is the full writer output (`Hammer Predictions 1`, ordinary translation defaults). The index variable occurs directly in the sole retained slot of `marked`, of known monomorphic, non-product type `One.t`; its outer guard is atomic, not a subset or expanded enum. `check.py` tests the historical omission criterion for **this one inverse**. The revised criterion retains the opaque carrier guard. The script keeps every baseline byte and appends `marked(X) => X=k` universally closed. This is not an implementation or run of a new plugin option.

| Whole problem | Result |
|---|---|
| Baseline | Vampire 5.0.1: CounterSatisfiable, 2 elements |
| Append omitted-guard inverse | E 3.5.11: Theorem (`True = False`) |
| Same, remove conjecture | E: Unsatisfiable |
| Same addition, remove only `Sem.total` | Vampire: CounterSatisfiable |
| Same addition, instead guard just the lifted lambda equation by `One.t(X)` | Vampire: CounterSatisfiable |

Why: the ordinary lambda equation is universally quantified **without** `One.t(X)`. `Sem.total`, congruence on `happ`, the two application bridges, and the truth of `True` therefore entail `marked(X)` for **every FOL value**. The guarded inverse constrains only the singleton carrier; the added inverse forces the *entire FOL domain* to equal `k`. That contradicts the standard `p(True)` and `~p(False)` premises even without a conjecture. See `omit-axioms.log` for the refutation. The last row is a one-formula control, not a run under `ClosureGuards`.

The two elements in `base.log` are distinct: `k` is element 1, the carrier contains only 1, and `marked` contains both. Element 2 falsifies the appended inverse. As a cross-check of the **whole** model, CVC4 1.8 finds the interpretation tables satisfiable and proves from them the conjunction of every baseline axiom, the negated conjecture, and the negated addition (`tables.log`, `verify.log`). This is a spurious ATP success on a refutable Rocq goal, not a reconstructed proof or an inconsistency of Rocq.
