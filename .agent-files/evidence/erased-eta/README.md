# An axiom-free counterexample to dropping an abstract index guard

Rocq proves the selected function equality by conversion. The carrier is a sealed primitive record with a single proof field. Rebuilding a record from that field gives the original record by eta. Composing the field proof with reflexivity reduces to the original proof. The module exposes the resulting equality at its abstract carrier. Both `Print Assumptions total` and `Print Assumptions false_goal` report `Closed under the global context`. [Rocq definitions](EtaSem.v) · [Selected Hammer call and proof of the negated goal](EtaChoice.v)

The sole constructor of `marked` proves `marked(point eq_refl)`. The selected equality identifies `marked` with a lambda whose argument occurs only inside the proof supplied to `point`. Erasure translates that application to the constant `point`. Unguarded lambda lifting, ordinary application bridges, and the selected equality therefore give `marked(X)` for every FOL object. Forcing the inverse to say `marked(X) → X = point` identifies even the representatives of truth and falsity.

| Input for `True = False` | Prover | SZS status |
|---|---|---|
| Original input from `hammer [total hit marked]`, with the carrier guard | Vampire finite model builder | CounterSatisfiable |
| Remove only the outer guard at the inverse's original name and position | E | Theorem |
| Also remove the conjecture | E | Unsatisfiable |
| Keep the omitted inverse and guard the erased input in all three lifted lambda equations | Vampire finite model builder | CounterSatisfiable |

The last control includes the specialized lambda's predicate and term equations and the generic lambda's predicate equation. The revised Stage 2H retains the guard of the opaque binder in the inverse itself. That produces the first row on this example. All four runs use the same selected declarations.

Run `python3 .agent-files/evidence/erased-eta/check.py` from the checkout with the workspace plugin installed and `rocq`, `vampire` and `eprover` on PATH. The script compiles both fixtures in a temporary directory, reads the actual Hammer input recorded in the debug output, checks the shape of each edit and requires the four statuses above. Verified with Rocq 9.2, Vampire 5.0.1 and E 3.5.11. [Reproduction script](check.py)
