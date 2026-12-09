CoqHammer (dev) for Rocq 9.2 (use other branches for other versions of Rocq)

[![Docker CI][docker-action-shield]][docker-action-link]

[docker-action-shield]: https://github.com/lukaszcz/coqhammer/actions/workflows/docker-action.yml/badge.svg?branch=rocq-9.2
[docker-action-link]: https://github.com/lukaszcz/coqhammer/actions?query=workflow:"Docker%20CI"

CoqHammer video tutorial:
[part 1 (sauto)](https://www.youtube.com/watch?v=0c_utk9bVgU&list=PLXXF_svQE_b-9A5p2OKU7Tjz-NcE7H2xg),
[part 2 (hammer)](https://www.youtube.com/watch?v=EEmpVCSqShA&list=PLXXF_svQE_b_vja6TWFbGNB266Et8m5yC).

Since version 1.3, the CoqHammer system consists of two major separate components.

1. The `sauto` general proof search tactic for the Calculus of
   Inductive Construction.

2. The `hammer` automated reasoning tool which combines learning from
   previous proofs with the translation of problems to the logics of
   external automated systems and the reconstruction of successfully
   found proofs with the `sauto` procedure.

See the [CoqHammer webpage](https://coqhammer.github.io) for
documentation and installation instructions.

Translation and reconstruction options
--------------------------------------
Each option below is set with `Set Hammer <Option>.` and unset with
`Unset Hammer <Option>.`; the effect described is that of the option set.
The translation options change the problem given to the provers:

- `InversionGuardOmission` (default: on): the inversion axiom of an
  inductive family, which says by which constructor an object of the family
  is built, and its rules at patterns have no typing condition on the
  parameters and indices of the family; the membership of the object in
  the family is their only typing premise, except for an index that
  determines a constructor argument of an enumeration or subset instance.
- `MembershipBridge` (default: off): an enumeration, subset or empty type
  that occurs as a term with no type variable in it, such as `bool` in
  `list bool`, gets an axiom that states membership in the type by its
  definition (`x : bool` iff `x = true` or `x = false`; `x` in
  `{n : nat | P n}` iff `x` is a `nat` with `P x`), so that a statement
  instantiated at the type applies to its elements. Without it the provers
  cannot apply a polymorphic statement instantiated at such a type to an
  element written with a constructor of the type, such as `true`, or held
  by a variable of the type: `forall A (a : A), Q A a` does not give
  `Q bool true`. Set it when a goal needs such an instance.
- `AppliedTyping` (default: on): a constant of a function type whose target
  is not a proposition also gets its typing in applied form,
  `forall args, c args : R` under conditions on the arguments, which spares
  the provers a step at each application of the constant.
- `MutualFixpoints` (default: on): the equations of a function of a mutual
  `Fixpoint ... with ...` block name the other functions of the block by
  their own constants, as in `even (S x) = odd x`, and the problem holds
  their definitions too; unset, each of them is a fresh symbol with
  equations of its own, unrelated to its constant.
- `IndexTerms` (default: on): the indices in the result type of a
  constructor are read as written, with their constructor heads exposed
  (`S n + m` as `S (n + m)`) and a function call kept by its name; unset,
  the result type is evaluated to normal form.
- `InversionSimplification` (default: on): the inversion axiom states a
  field of a constructor that is an index of its result by that index,
  with no existential witness and equation for it; the two forms are
  equivalent.
- `PredicatePatternRules` (default: off): an inductive predicate also gets
  its inversion at constructor patterns of its indices, such as
  `ev (S (S k)) -> ev k` and `~ ev 1`.
- `DataPatternRules` (default: off): the same for an indexed data type,
  such as `v : vec A (S k)` being some `vcons a w`, and `fin 0` being empty.
- `LocalFacts` (default: off): a hypothesis `h : I u` of the goal, for an
  inductive family `I`, also gets the inversion of its type at its indices
  `u`, read also through the equalities among the hypotheses: for
  `h : fin (S n)`, or for `h : fin k` next to `e : k = S n`, `h = F1` or
  `h = FS y` for some `y`.

The reconstruction option:

- `OwnerRetention` (default: on): when `hammer` clears the context before
  reconstruction, it also keeps the hypotheses that the axioms used by the
  provers come from, besides those the provers name.

The inversion axioms without their typing conditions are a heuristic: they
do not follow from the inductive definition in every case, so the provers
may find a proof that cannot be reconstructed. Rocq checks every
reconstructed proof, so this never yields an unsound result. When the
provers succeed and reconstruction fails, try again after
`Unset Hammer InversionGuardOmission.`; with it unset, the typing conditions
at an element of an enumeration such as `bool`, as in a family indexed by
`true :: l`, are provable only with `MembershipBridge` set, so set it as well.
Two cases are known in which the axioms without the typing conditions are
contradictory, so that the provers prove any goal; both have an equality
between functions among the premises: one proved by functional and
propositional extensionality, such as `marked = fun _ => True`, and one that
Rocq proves by conversion, without axioms, at a primitive record type whose
only field is a proof, hidden behind a module signature.

Requirements
------------
- [Rocq 9.2](https://rocq-prover.org/)
- for `hammer`: automated provers
  ([Vampire](https://vprover.github.io/download.html),
  [CVC4](http://cvc4.cs.stanford.edu/downloads/),
  [Eprover](http://www.eprover.org), and/or
  [Z3](https://github.com/Z3Prover/z3/releases))

Copyright and license
---------------------

Copyright (c) 2017-2026, Lukasz Czajka.\
Copyright (c) 2017-2018, Cezary Kaliszyk, University of Innsbruck.

Distributed under the terms of LGPL 2.1, see the file
[LICENSE](LICENSE).

See [CREDITS](CREDITS.md) for a full list of contributors.
