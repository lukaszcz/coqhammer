# Fixed ATP outputs for `spec_replay.v`, `spec_minimize.v`, `mutual_fixpoints_transl.v`, `index_terms_atp.v`, the fake-prover cases and `hook_modes.v`

`spec_replay.v` replays these files with `hammer_replay "<format>" "<file>"`,
and `spec_minimize.v`, `mutual_fixpoints_transl.v` and `index_terms_atp.v`
write the minimized problems of some of them with
`hammer_replay_min "<format>" "<file>" "<out.p>"`; none of them runs a
prover (`../check-index-terms-atp.sh` runs E and Vampire on the problem
`index_terms_atp.v` writes).
The cases of `../fake_cases/` run `hammer` live with the fake provers of
`../fakebin/`, which print some of these files in place of a prover's
(filtered) output; each case names the files it uses in its `fake-env`
lines.
`../run-hook-modes.sh` places some of them as the outputs
`atp/o/<prover>-<cell>/<lemma>.p` that the `reconstr` mode of
`hammer_hook` replays in `hook_modes.v`.
`rule_invariance.v` writes with `hammer_replay_min` the minimized
problems of the cores `rule-*.out` and `hinv-{ev,fin,vec,allp,famc}.out`
described below, and of `hinv.out` for `packet`, in which
`../check-rule-invariance.sh` requires the local fact of `h` that the
problems of g01 state.
The axiom names refer to the declarations of `spec_defs.v` (module
`spec_defs`), in `owner-qualified-global.out` to a lemma of
`spec_replay.v`, whose short name is also that of the hypothesis
`owner-bare-hypothesis.out` names, and in `pinned.out` to the inductive
`pinned` of `spec_replay.v`, and in `mutual-odd.out` to the fixpoint `odd`
and in `mutual-par.out` to the definition `par` and the fixpoint `od3` of
`mutual_fixpoints_transl.v` (module `mutual_fixpoints_transl`), and in
`index-good.out` to the constructor `good` of `index_terms_atp.v` (module
`index_terms_atp`), and in `hinv-evn.out`, `hinv-odd.out` and `hinv-ta.out`
to the families of `chain_defs.v` (module `chain_defs`), and in
`evenish-vampire.out` to the predicate `evenish` of `spec_replay.v`, and in
`rule-allp.out`, `hinv-allp.out`, `rule-famc.out` and `hinv-famc.out` to
the families `allp` and `fam_c` of `rule_invariance.v` (module
`rule_invariance`); renaming a
declaration there, or the names given by `intros`, invalidates the files.
The real captures also name objects of the standard library, as premises
and in the owners and definitions of the decoded record:
`g05-vampire.contradictory.out` names `Stdlib.ZArith.Znat.Nat2Z.inj_0`,
`Stdlib.micromega.ZifyInst.Op_O`, `Corelib.BinNums.IntDef.Z.of_N` and
others, which the replays resolve and `check-fake-provers.sh` compares
exactly.  A rename in the standard library, as on a migration to another
Rocq version, therefore breaks the replays `g05_vampire_contradictory` and
`g05_vampire_contradictory_unretained` of `spec_replay.v` and the fake case
`contradictory`, and likewise any fixture whose real capture names a
library object that is renamed, as `nodup-fact-vampire.out` names
`Stdlib.Lists.List.NoDup`; recapturing the file as described below is the
remedy.
The cores also name axioms as the translation emits them (`$_inversion_…`,
`$_typeof_…`, `$_def_…` and the premise names), and the checkers compare the
decoded record exactly, so a change of those names, or of the sections
`prn_atp_info` prints, means recapturing or editing the affected cores and
the expectations of their checkers.

## How the captures were made

Revision: `9e09240` with the change that adds `hammer_replay` on top; that
change does not touch the translation, so the problems are those of
`9e09240`. `g05-vampire.contradictory.out` was captured later, at
`6838b76`, whose translation is still that of `9e09240`. Rocq 9.2.0,
E 3.5.11 (Countess Grey), Vampire 5.0.1 (commit `1b13eaf`).

Each goal was stated against `spec_defs.v` with the qualified family name,
introduced with the names below and dumped at `Set Hammer Predictions 128`
(all other options at their defaults; `g05-vampire.contradictory.out` alone
comes from a dump at the default of 1024 predictions, see below), in a file
that starts with `From Hammer Require Import Hammer.` and
`Require Import spec_defs.`:

```coq
Goal forall n, spec_defs.packet n -> P n.
Proof. intros n h. hammer_dump "g01.p". Abort.
```

The provers were run on the dump with the plugin's own command lines and
output filters (`call_eprover` and `call_vampire` in `src/plugin/provers.ml`)
at a time limit of 20 s:

```sh
htimeout 21 eprover -s --cpu-limit=20 --auto-schedule -R --print-statistics -p \
  --tstp-format g01.p 2>/dev/null | grep "file[(]'\|[#%] SZS" > g01-eprover.out
htimeout 21 vampire --mode casc -t 20 --proof tptp --output_axiom_names on \
  g01.p 2>/dev/null | grep "file[(]'\|% SZS" > g01-vampire.out
```

The premise count is the number of formulas in the dumped problem, the
conjecture included.

`g01-cvc4.out` was captured later, with CVC4 1.8 on the plugin's g01 problem
at `5840097`, whose dump of g01 is still the one of 390 formulas, using the
command line of `call_cvc4` with the limit in milliseconds (`--tlimit
20000`): the unit CVC4 reads, and the one `call_cvc4` has passed since it was
corrected to it (at `5840097` it still passed seconds):

```sh
htimeout 21 cvc4 --tlimit 20000 --dump-unsat-cores-full g01.p > g01-cvc4.out
```

`g01-z3.out` was captured later still, at `de0d800`, whose dump of g01 is
still the one of 390 formulas, with `z3_tptp` (Z3tptp 4.16.0.0) and the
command line of `call_z3` at the limit of 20 s:

```sh
htimeout 21 z3_tptp -c -t:20 -file:g01.p 2>/dev/null > g01-z3.out
```

On the dumps of g03 and g05, `z3_tptp` found no proof within that limit.

`p01-eprover.omission.out` and `g08-eprover.omission.out` were captured on
top of `7df4d61`, with the translation that omits the outer typing guards of
inversion axioms (`Hammer InversionGuardOmission`, on by default), from dumps
at `Set Hammer Predictions 1024` with the E command line above.  g08 is
`forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y` (`n x`).  E
proves both in under a second; on the dumps of the same goals with `Unset
Hammer InversionGuardOmission` it reports `GaveUp` at the limit of 20 s.

### Cores of the rules at patterns and of the local facts

The cores that cite a rule at a pattern, `$_inversion_<family>$<n>`, or a
local fact, `$_hinv_<h>$<family>[$<e>]`, were captured at `1f7e431` with
Rocq 9.2.0, E 3.5.11 and Vampire 5.0.1, from reduced problems.  Each goal
of the table below was stated in a file that starts with
`From Hammer Require Import Hammer.` and `Require Import spec_defs.`
(with `Require chain_defs.` for the families of `chain_defs.v`, and
`From Stdlib Require Import List.` for `NoDup`), introduced with the names
given and dumped with `hammer_dump` under the switch that emits the
record: `Hammer PredicatePatternRules`, `Hammer DataPatternRules` or
`Hammer LocalFacts`, every other option at its default and
`Set Hammer Predictions 128`, but 16 for the goal over `NoDup`, at which
the inductive `NoDup` is not among the premises selected (no inverse of
it, no rule of it at a pattern, no typing of it) while its constructors
are.  The goal over `evenish` was dumped from a file named `spec_replay.v`,
so that its records name `spec_replay.evenish`, that declares `evenish` as
`../spec_replay.v` does and nothing else:

```coq
From Hammer Require Import Hammer.
Require Import spec_defs.

Inductive evenish : nat -> Prop :=
| evenish_O : evenish 0
| evenish_SS : forall n, evenish n -> evenish (S (S n)).

Set Hammer LocalFacts.
Set Hammer Predictions 128.
Goal forall i k, i = S (S (S (S k))) -> evenish i -> evenish k.
Proof. intros i k e h. hammer_dump "evenish.p". Abort.
```

Each dump was then cut down by hand to the records listed, each kept as
the line of the dump that states it: the conjecture, the axioms of the
hypotheses the proof needs, and the one rule or fact under test, written
to the problem named in the table.  E and Vampire were run on that
problem with the command lines of `../atp-lib.sh` (`run_eprover_on`,
`run_vampire_on`, with their wall-clock bound) at 20 s, under a
virtual-memory limit of 8 GB
(`ulimit -v 8000000`), and their outputs filtered as the plugin filters
them:

```sh
eprover -s --cpu-limit=20 --auto-schedule -R --print-statistics -p \
  --tstp-format p01-rule.p 2>&1 |
  grep "file[(]'\|[#%] SZS" > p01-rule-eprover.out
vampire --mode casc -t 20 --proof tptp --output_axiom_names on \
  g03-rule.p 2>&1 | grep "file[(]'\|% SZS" > g03-rule-vampire.out
```

Both provers prove every problem of the table, and both cite the same
records, the typings no proof needs left out, but for `p01-rule.p`: on it
Vampire answers `Timeout`, every strategy of its schedule that finds the
refutation aborting with `SIGSEGV` (a single strategy, without
`--mode casc`, proves it at once).  One output per problem is kept, that
of the prover the table names; its premise count in the table of the files
below is the number of records of the reduced problem, the conjecture
included.

| problem | goal (intros) | switch | records kept | core |
|---|---|---|---|---|
| `p01-rule.p` | p01 `forall n, ev (S (S n)) -> ev n` (`n h`) | `PredicatePatternRules` | `$_inversion_spec_defs.ev$3`, `$_typeof_n`, `h`, `_HAMMER_GOAL` | `p01-rule-eprover.out`, E |
| `g03-rule.p` | g03 (`A n v`) | `DataPatternRules` | `$_inversion_spec_defs.vec$2`, `$_typeof_A`, `$_typeof_n`, `$_typeof_v`, `$tdef_A`, `_HAMMER_GOAL` | `g03-rule-vampire.out`, Vampire |
| `g01-fact.p` | g01 `forall n (h : packet n), P n` (`n h`) | `LocalFacts` | `$_hinv_h$spec_defs.packet`, `_HAMMER_GOAL` | `hinv.out`, E |
| `nodup.p` | `forall (x y : nat) l (h : NoDup (x :: y :: l)), ~ In x (y :: l)` (`x y l h`) | `LocalFacts` | `$_hinv_h$Stdlib.Lists.List.NoDup`, `_HAMMER_GOAL` | `nodup-fact-vampire.out`, Vampire |
| `ev-eq.p` | `forall k m (e : k = S (S m)) (h : ev k) (u : bool), ev m` (`k m e h u`) | `LocalFacts` | `$_hinv_h$spec_defs.ev$e`, `_HAMMER_GOAL` | `hinv-equality.out`, E |
| `evenish.p` | `forall i k, i = S (S (S (S k))) -> evenish i -> evenish k` (`i k e h`) | `LocalFacts` | `$_hinv_h$spec_replay.evenish$e`, `_HAMMER_GOAL` | `evenish-vampire.out`, Vampire |
| `hinv-evn.p` | `forall n (h : evn (S (S (S n)))), odd n` (`n h`) | `LocalFacts` | `$_hinv_h$chain_defs.evn`, `_HAMMER_GOAL` | `hinv-evn.out`, Vampire |
| `hinv-odd.p` | `forall n (h : odd (S (S n))), odd n` (`n h`) | `LocalFacts` | `$_hinv_h$chain_defs.odd`, `_HAMMER_GOAL` | `hinv-odd.out`, E |
| `hinv-ta.p` | `forall n m (h : ta nat (S (S n)) (S m)), nd n` (`n m h`) | `LocalFacts` | `$_hinv_h$chain_defs.ta`, `_HAMMER_GOAL` | `hinv-ta.out`, Vampire |
| `hinv-three.p` | `forall n m k (h1 : ev (S (S n))) (h2 : ev (S (S m))) (h3 : ev (S (S k))), ev n /\ ev m /\ ev k` (`n m k h1 h2 h3`) | `LocalFacts` | `$_hinv_h1$spec_defs.ev`, `$_hinv_h2$spec_defs.ev`, `$_hinv_h3$spec_defs.ev`, `_HAMMER_GOAL` | `hinv-three.out`, E |
| `hinv-four.p` | the goal of `hinv-three.p` with `j` and `h4 : ev (S (S j))` added and `ev j` conjoined (`n m k j h1 h2 h3 h4`) | `LocalFacts` | the records of `hinv-three.p` and `$_hinv_h4$spec_defs.ev` | `hinv-four.out`, E |

## Files

| file | goal (intros) | format | prover | premises | status |
|---|---|---|---|---|---|
| `g01-eprover.out` | g01 `forall n, packet n -> P n` (`n h`) | `eprover` | E 3.5.11 | 390 | `Theorem`, real |
| `g01-vampire.out` | g01 (`n h`) | `vampire` | Vampire 5.0.1 | 390 | `Theorem`, real |
| `g01-typing-only.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**: `$_typeof_h` and the conjecture only, no inverse |
| `g01-cvc4.out` | g01 (`n h`) | `cvc4` | CVC4 1.8 | 390 | `Theorem`, real |
| `g01-z3.out` | g01 (`n h`) | `z3` | Z3tptp 4.16.0.0 | 390 | `Theorem`, real |
| `g03-eprover.out` | g03 `forall A n (v : vec A (S n)), exists x t, v = vcons A n x t` (`A n v`) | `eprover` | E 3.5.11 | 450 | `Theorem`, real |
| `g05-vampire.out` | g05 `forall (x : fin 0), False` (`x`) | `vampire` | Vampire 5.0.1 | 293 | `Theorem`, real |
| `g05-vampire.contradictory.out` | g05 (`x`) | `vampire` | Vampire 5.0.1 | 2707 | `ContradictoryAxioms`, real |
| `g05-eprover.contradictory.out` | g05 (`x`) | `eprover` | E 3.5.11 | 293 | `ContradictoryAxioms`, real |
| `g05-eprover.timeout.out` | g05 (`x`) | `eprover` | E 3.5.11 | 293 | **synthetic status**, a negative: `g05-eprover.contradictory.out` with its status line rewritten to `% SZS status Timeout`; the proof records are E's |
| `g05-eprover.gaveup.out` | g05 (`x`) | `eprover` | E 3.5.11 | 293 | **synthetic status**, a negative: `g05-eprover.contradictory.out` with its status line rewritten to `% SZS status GaveUp`; the proof records are E's |
| `g05-vampire.timeout.out` | g05 (`x`) | `vampire` | Vampire 5.0.1 | 2707 | **synthetic status**, a negative: `g05-vampire.contradictory.out` with its status line rewritten to `% SZS status Timeout for g05`; the proof records are Vampire's |
| `g05-vampire.gaveup.out` | g05 (`x`) | `vampire` | Vampire 5.0.1 | 2707 | **synthetic status**, a negative: `g05-vampire.contradictory.out` with its status line rewritten to `% SZS status GaveUp for g05`; the proof records are Vampire's |
| `g05-vampire.padded.out` | g05 (`x`) | `vampire` | none, edited | — | **synthetic**: `g05-vampire.out` with two records added before the end of the proof, for the lemmas `Stdlib.Arith.PeanoNat.Nat.add_0_r` and `Stdlib.Arith.PeanoNat.Nat.add_comm`, which are among the 128 premises selected for g05 and which the proof does not need |
| `g05-vampire.contradictory-small.out` | g05 (`x`) | `vampire` | none, edited | — | **synthetic status**: `g05-vampire.out` with its status line rewritten to `% SZS status ContradictoryAxioms for g05`; its five records are those E reports as `ContradictoryAxioms` in `g05-eprover.contradictory.out` |
| `g07-eprover.out` | g07 `forall k (h : appf k), exists n m, k = f n m` (`k h`) | `eprover` | E 3.5.11 | 394 | `Theorem`, real |
| `g07-vampire.out` | g07 (`k h`) | `vampire` | Vampire 5.0.1 | 394 | `Theorem`, real |
| `p01-eprover.out` | p01 `forall n, ev (S (S n)) -> ev n` (`n h`) | `eprover` | E 3.5.11 | 296 | `Theorem`, real |
| `p01-vampire.out` | p01 (`n h`) | `vampire` | Vampire 5.0.1 | 296 | `Theorem`, real |
| `p01-eprover.omission.out` | p01 (`n h`) | `eprover` | E 3.5.11 | 2708 | `Theorem`, real; inverses without outer typing guards |
| `g08-eprover.omission.out` | g08 `forall n (x : fin (S n)), x = F1 n \/ exists y, x = FS n y` (`n x`) | `eprover` | E 3.5.11 | 2743 | `Theorem`, real; inverses without outer typing guards |
| `p01-introduced.out` | p01, introduced by `hammer_hook` in the mode `reconstr intros` (`n H`) | `cvc4` | none, hand-written | — | **synthetic**: `$_inversion_spec_defs.ev`, `$_typeof_n`, the bare proof hypothesis `H` and the conjecture |
| `p01-introduced-unnamed.out` | p01 (`n H`), as for `p01-introduced.out` | `cvc4` | none, hand-written | — | **synthetic**, a negative: `p01-introduced.out` without `H`, which reconstruction then clears |
| `owner-unicode.out` | `forall n (δ : n = 0) (u : bool), n = 0` (`n δ u`) | `cvc4` | none, hand-written | — | **synthetic**: the bare proof hypothesis `δ`, encoded as `tptp_out` writes it (`'~ce~b4'`), only |
| `owner-local-def.out` | `forall (k : nat) (u : bool), exists m : nat, m = m` (`k u`, then `pose (d := S k)`) | `cvc4` | none, hand-written | — | **synthetic**: `$_def_d` only |
| `owner-applied-typing.out` | `forall (f : nat -> nat) (u : bool), exists m : nat, m = m` (`f u`) | `cvc4` | none, hand-written | — | **synthetic**: `$_typeof_f$applied`, the applied typing of `f` without its membership, only |
| `owner-qualified-global.out` | `forall n (shadowed : bool), n + 0 = n` (`n shadowed`) | `cvc4` | none, hand-written | — | **synthetic**: the lemma `spec_replay.shadowed` only |
| `owner-bare-hypothesis.out` | `forall n (shadowed : n + 0 = 1) (u : bool), n + 0 = 1` (`n shadowed u`) | `cvc4` | none, hand-written | — | **synthetic**: the bare proof hypothesis `shadowed`, named like the lemma `spec_replay.shadowed`, only |
| `inversion-generic.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**, the control of the generic inverse: `$_inversion_spec_defs.packet` and `$_typeof_h` |
| `p01-rule-eprover.out` | p01 (`n h`) | `eprover` | E 3.5.11 | 4 | `Theorem`, real, from `p01-rule.p`: `$_inversion_spec_defs.ev$3`, the rule of `ev` at `S (S _)`, the proof hypothesis `h` and the conjecture |
| `g03-rule-vampire.out` | g03 (`A n v`), and in `spec_replay.v` with an unrelated local (`A n v u`) | `vampire` | Vampire 5.0.1 | 6 | `Theorem`, real, from `g03-rule.p`: `$_inversion_spec_defs.vec$2`, the rule of `vec` at `S _`, `$tdef_A`, `$_typeof_v` and the conjecture |
| `nodup-fact-vampire.out` | `forall (x y : nat) l (h : NoDup (x :: y :: l)), ~ In x (y :: l)` (`x y l h`) | `vampire` | Vampire 5.0.1 | 2 | `Theorem`, real, from `nodup.p`: `$_hinv_h$Stdlib.Lists.List.NoDup`, the local fact of `h` in `NoDup` of the standard library, and the conjecture |
| `evenish-vampire.out` | `forall i k, i = S (S (S (S k))) -> evenish i -> evenish k`, with `evenish` of `spec_replay.v` (`i k e h`) | `vampire` | Vampire 5.0.1 | 2 | `Theorem`, real, from `evenish.p`: `$_hinv_h$spec_replay.evenish$e`, the local fact of `h` chained through `e`, and the conjecture |
| `hinv.out` | g01 (`n h`), and `forall n (h : packet n), ev 16` (`n h`) | `eprover` | E 3.5.11 | 2 | `Theorem`, real, from `g01-fact.p`: `$_hinv_h$spec_defs.packet`, the local fact of `h` in `packet`, and the conjecture; read by `spec_replay.v`, `spec_minimize.v` and `rule_invariance.v` |
| `hinv-equality.out` | `forall k m (e : k = S (S m)) (h : ev k) (u : bool), ev m` (`k m e h u`) | `eprover` | E 3.5.11 | 2 | `Theorem`, real, from `ev-eq.p`: `$_hinv_h$spec_defs.ev$e`, the local fact of `h` with the local equality `e`, and the conjecture |
| `hinv-three.out` | `forall n m k (h1 : ev (S (S n))) (h2 : ev (S (S m))) (h3 : ev (S (S k))), ev n /\ ev m /\ ev k` (`n m k h1 h2 h3`) | `eprover` | E 3.5.11 | 4 | `Theorem`, real, from `hinv-three.p`: `$_hinv_h1$spec_defs.ev`, `$_hinv_h2$spec_defs.ev`, `$_hinv_h3$spec_defs.ev` and the conjecture |
| `hinv-four.out` | the goal of `hinv-three.out` with `j` and `h4 : ev (S (S j))` added and `ev j` conjoined (`n m k j h1 h2 h3 h4`) | `eprover` | E 3.5.11 | 5 | `Theorem`, real, from `hinv-four.p`: the three local facts of `hinv-three.out`, `$_hinv_h4$spec_defs.ev` and the conjecture |
| `hinv-evn.out` | `forall n (h : evn (S (S (S n)))), odd n`, with `evn` and `odd` of `chain_defs.v` (`n h`) | `vampire` | Vampire 5.0.1 | 2 | `Theorem`, real, from `hinv-evn.p`: `$_hinv_h$chain_defs.evn`, a local fact in the first family of a mutual block of two, and the conjecture |
| `hinv-odd.out` | `forall n (h : odd (S (S n))), odd n`, with `odd` of `chain_defs.v` (`n h`) | `eprover` | E 3.5.11 | 2 | `Theorem`, real, from `hinv-odd.p`: `$_hinv_h$chain_defs.odd`, a local fact in the second family of that block, and the conjecture |
| `hinv-ta.out` | `forall n m (h : ta nat (S (S n)) (S m)), nd n`, with `ta` and `nd` of `chain_defs.v` (`n m h`) | `vampire` | Vampire 5.0.1 | 2 | `Theorem`, real, from `hinv-ta.p`: `$_hinv_h$chain_defs.ta`, a local fact in the first family of a mutual block of three, and the conjecture |
| `ev-inverse.out` | `ev 16` (no locals) | `cvc4` | none, hand-written | — | **synthetic**: `$_inversion_spec_defs.ev` and the conjecture only |
| `vec-inverse.out` | `forall n m : nat, Nat.eqb n m = true -> n = m` (`n m`), and g01 (`n h`) in the fake cases `retry` and `no_retry`, as a first proof that cannot reconstruct it | `cvc4` | none, hand-written | — | **synthetic**: `$_inversion_spec_defs.vec` and the conjecture only; no local of the goal is in `vec` |
| `ev-hidden.out` | `forall n (h : ev_twice (S (S n))), ev n`, with `ev_twice` of `spec_replay.v`, which unfolds to `ev` through two definitions (`n h`) | `cvc4` | none, hand-written | — | **synthetic**: `$_inversion_spec_defs.ev`, `$_typeof_h` and the conjecture |
| `unresolved-bare.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**, a negative: the bare premise name `foo$bar`, which is not an identifier and resolves to nothing, and `$_typeof_h` |
| `unresolved-inversion.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**, a negative: `$_inversion_no.such`, the inverse of a family that does not exist, and `$_typeof_h` |
| `inversion-not-inductive.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**, a negative: `$_inversion_Nat.add`, an inverse of a global that is not an inductive type, and `$_typeof_h` |
| `unresolved-hinv.out` | g01 (`n h`) | `cvc4` | none, hand-written | — | **synthetic**, a negative: `$_hinv_h$no.such`, a local fact of `h` in a family that does not exist, only |
| `pinned.out` | `forall (y : fin 2) (x : pinned (existT _ 2 y)), y = F1 1`, with `pinned` of `spec_replay.v` (`y x`) | `cvc4` | none, hand-written | — | **synthetic**: `$_inversion_spec_replay.pinned`, the bare proof hypothesis `x` and the conjecture |
| `mutual-odd.out` | `odd 1 = true`, with `odd` of `mutual_fixpoints_transl.v`, declared with `even` by one `Fixpoint ... with ...` (no locals) | `cvc4` | none, hand-written | — | **synthetic**: the successor equation `$_def_mutual_fixpoints_transl.odd$S` only |
| `mutual-par.out` | `par 1 = true`, with `par n := od3 n` and `od3` of `mutual_fixpoints_transl.v`, declared with `ev3` by one `Fixpoint ... with ...` (no locals) | `cvc4` | none, hand-written | — | **synthetic**: the definition `$_def_mutual_fixpoints_transl.par` and the successor equation `$_def_mutual_fixpoints_transl.od3$S` only |
| `index-good.out` | `Good (1 + k)`, with `Good` of `index_terms_atp.v` (`k`) | `cvc4` | none, hand-written | — | **synthetic**: the constructor statement `index_terms_atp.good` only |

The cores of `rule_invariance.v` are hand-written, **synthetic**, in the
`cvc4` format, each naming one record and nothing else: the rule of a
family at one pattern, `$_inversion_<family>$<n>`, or the local fact of the
hypothesis `h` in it, `$_hinv_h$<family>`.  Each goal is introduced with
`intros`, its hypothesis named `h`; `rule-packet.out` names the generic
inverse of `packet`, which has no rule at a pattern.  They are written by
hand although the translation emits the records they cite because
`hammer_replay_min` reads them only for the choice of one record name, and
no prover run or reconstruction rests on them.

| file | goal | record |
|---|---|---|
| `rule-ev.out` | `forall n (h : ev (S (S (S (S n))))), ev n` | `$3` |
| `hinv-ev.out` | the goal of `rule-ev.out` | the fact of `h` |
| `rule-fin.out` | `forall n (h : fin (S n)), h = F1 n \/ ...` | `$2` |
| `hinv-fin.out` | the goal of `rule-fin.out` | the fact of `h` |
| `rule-vec.out` | `forall n (h : vec bool (S (S n))), exists ...` | `$2` |
| `hinv-vec.out` | the goal of `rule-vec.out` | the fact of `h` |
| `rule-packet.out` | g01 `forall n (h : packet n), P n` | the inverse |
| `rule-allp.out` | `forall l (h : allp nat _ (1 :: 2 :: l)), 0 < 2` | `$2` |
| `hinv-allp.out` | the goal of `rule-allp.out` | the fact of `h` |
| `rule-famc.out` | `forall k (h : fam_c (S (S (S k)))), True` | `$1` |
| `hinv-famc.out` | the goal of `rule-famc.out` | the fact of `h` |

Vampire did not prove g03 within 20 s (`Timeout`), so g03 has only the E
capture. For g05, whose hypothesis `x : fin 0` lies in an empty fiber, E
refutes the axioms without the conjecture (`ContradictoryAxioms`), while
Vampire reports `Theorem` with the same five records, none of them the
conjecture. On the dump of g05 at the default `Hammer Predictions` (1024),
2707 formulas, Vampire with the same command line reports
`ContradictoryAxioms`, with a core of sixteen records that adds library
arithmetic to the inverse of `fin` and the typing of `x`; that output is
`g05-vampire.contradictory.out`. Both `ContradictoryAxioms` files are
replayed as they were captured.

`spec_replay.v` also replays `g01-vampire.out` against g01 with an
unrelated local added (`forall n (h : packet n) (u : bool), P n`, intros
`n h u`); the core names neither `u` nor anything about it.
