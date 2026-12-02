#!/usr/bin/env bash
# Checks the output of pattern_rules_pred.v ($1) and the problems it dumps
# into the directory $2.  The output is split at the lines
# "pattern_rules: <part>" the file prints.  Hammer_transl prints an axiom a
# line, "<name>: <formula>"; a rule at a pattern is named
# $_inversion_<family>$<n>, n the ordinal of its leaf.
set -euo pipefail

all=$1
dump=$2
assert_context=pattern_rules_pred
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
expected=$here/pattern_rules_pred.expected
marker="pattern_rules: "
c=pattern_rules_pred
ev=spec_defs.ev
dt=Corelib.Init.Datatypes
transl_parts=(fresh off on guarded closure conservative emitted)

for part in "${transl_parts[@]}" skipped dependent stats; do
  save_rule_part "$all" "$marker" "$part"
done

# The rules, the covers and the markers of the parts that print them, up to
# fresh identifiers, are pattern_rules_pred.expected.
pinned_rules "$marker" fresh guarded closure skipped dependent conservative \
  emitted > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "rules (differ from $expected up to fresh identifiers)"

# Off by default, before anything is translated.
out=$all
current=default
require_exact_line "the default of the switch" "Hammer PredicatePatternRules" \
  "Hammer PredicatePatternRules is off"

# Every rule is closed, and its family has exactly one generic inverse,
# printed before its rules.
for part in "${transl_parts[@]}"; do
  require_rules_after_inverse "$part"
done

# The rules emitted, by family: at O, S(O) and S(S(k)) ev has the rules at
# S(O) and S(S(k)), none at O, where the rule states nothing; lastp at nil,
# at cons x nil and at cons x (cons y l); the mutual block only at O, where
# Up states the guard of its other index and Side holds in no fiber; fw
# none, its rule at S(n) stating a fresh witness; stepv at O alone; pd at
# ds O v and at ds (S k) v; and stk, ond, whose leaf states a lift of its
# own, noidx, which has no index, and the data family vec none.
for part in fresh on; do
  current=$part
  for check in "$ev:$ev\$2 $ev\$3" \
               "$c.lastp:$c.lastp\$1 $c.lastp\$2 $c.lastp\$3" \
               "$c.Up:$c.Up\$1" "$c.Side:$c.Side\$1" "$c.fw:" \
               "$c.stepv:$c.stepv\$1" "$c.stk:" "$c.ond:" \
               "$c.pd:$c.pd\$1 $c.pd\$2" "$c.noidx:" "spec_defs.vec:"; do
    family=${check%%:*}
    want=${check#*:}
    want=${want//$c./\$_inversion_$c.}
    want=${want//$ev\$/\$_inversion_$ev\$}
    got=$(rule_names "$part" "$family")
    [ "$got" = "$want" ] ||
      fail "$part (rules of $family: $got; expected $want)"
  done
done

# ev in both guard settings: ~ev(S(O)); ev(S(S(k))) -> Nat(k) & ev(k) with
# the guards omitted, and Nat(k) -> ev(S(S(k))) -> ev(k) with them stated.
s="$dt.S"
k='var_0_$Anonymous_#1'
for part in on guarded; do
  current=$part
  [ "$(formula "$part" "\$_inversion_$ev\$2")" = \
    "(~ @ ($ev @ ($s @ $dt.O)))" ] || fail "$part (the rule at S(O))"
done
at_ss="($ev @ ($s @ ($s @ $k)))"
nat="((\$HasType @ $k) @ $dt.nat)"
rule=$(formula on "\$_inversion_$ev\$3" | canonical_ids line)
[ "$rule" = "![$k : \$Any]: (((=> @ $at_ss) @ ((& @ $nat) @ ($ev @ $k))))" ] ||
  fail "on (the rule at S(S(k)): $rule)"
rule=$(formula guarded "\$_inversion_$ev\$3" | canonical_ids line)
[ "$rule" = "![$k : \$Any]: (((=> @ $nat) @ ((=> @ $at_ss) @ ($ev @ $k))))" ] ||
  fail "guarded (the rule at S(S(k)): $rule)"

# lastp: with the guards omitted no rule states a guard before its atom,
# and with them stated each rule states the guards of its parameters and
# of its variables first.
for name in 1 2 3; do
  rule=$(body "$(formula on "\$_inversion_$c.lastp\$$name")")
  atom="(((($c.lastp @ "
  [[ $rule == "((=> @ $atom"* || $rule == "(~ @ $atom"* ]] ||
    fail "on (an outer guard of lastp at $name: $rule)"
  rule=$(body "$(formula guarded "\$_inversion_$c.lastp\$$name")")
  guard='((=> @ (($HasType @ var_'
  [[ $rule == "$guard"*") @ Type)) @ $guard"* ]] ||
    fail "guarded (no guard of the parameters of lastp at $name: $rule)"
done

# The translation with the switch set states no axiom that it does not
# state with it unset but the rules: the axioms of the bundles of every
# family translated, ond's, whose leaf is side, included, are the same,
# rules left out, up to fresh identifiers.
require_only_rules_added off on

# Set, unset and set again in one process gives the translation of the
# first use of the process.
require_first_translation fresh on

# The charging modes: ev has the same cover in both; at the size allowance
# of once the inverse Side has no split in the conservative mode and two
# leaves when only what is emitted is charged, its rule at O emitted; Up
# has the same cover and rules in both.
for family in "$ev" $c.Up; do
  current="charging modes"
  [ "$(cover_of conservative "$family")" = "$(cover_of emitted "$family")" ] ||
    fail "$current (the cover of $family differs)"
done
current="charging modes"
[ "$(rule_names conservative "$c.Up")" = "\$_inversion_$c.Up\$1" ] &&
  [ "$(rule_names emitted "$c.Up")" = "\$_inversion_$c.Up\$1" ] ||
  fail "$current (the rules of Up)"
[[ $(cover_of conservative $c.Side) == *"root stop=size emit=no:root" ]] ||
  fail "$current (Side split in the conservative mode)"
[ -z "$(rule_names conservative $c.Side)" ] ||
  fail "$current (a rule of Side in the conservative mode)"
[ "$(cover_of emitted $c.Side | grep -c '^leaf ')" -eq 2 ] ||
  fail "$current (Side not split when only the emitted rules are charged)"
[ "$(rule_names emitted $c.Side)" = "\$_inversion_$c.Side\$1" ] ||
  fail "$current (the rules of Side when only the emitted rules are charged)"

# Why the leaves are skipped.
current=skipped
for check in "$c.stepv:no simplification" "$c.fw:recursion" \
             "$c.Up:recursion" "$c.Side:recursion"; do
  family=${check%%:*}
  cover_of skipped "$family" | grep -q "^leaf 2 .* emit=no:${check#*:}$" ||
    fail "$current (leaf 2 of $family not skipped for ${check#*:})"
done
cover_of skipped "$c.fw" | grep -q '^leaf 1 .* emit=no:says nothing$' ||
  fail "$current (leaf 1 of fw)"
cover_of skipped "$c.stk" | grep -q '^leaf 1 .* root stop=no demand ' ||
  fail "$current (stk split)"
cover_of skipped "$c.ond" | grep -q '^leaf 1 .* emit=no:side axiom$' ||
  fail "$current (the leaf of ond)"

# Both leaves of pd rest on dependent injectivity, and their rules are
# emitted.
current=dependent
[ "$(cover_of dependent "$c.pd" | grep -c ' dependent=yes .* emit=yes$')" \
  -eq 2 ] || fail "$current (the leaves of pd)"

# The covers computed: none for a dump with the switch unset; with it set
# none for the closures of vec and noidx, one for that of ev.
out=$scratch/stats
current=stats
mapfile -t counts < <(lines_with_prefix "covers=")
[ "${counts[*]:1}" = "covers=0 covers=0 covers=0 covers=1" ] ||
  fail "$current (${counts[*]})"
grep -Fq "fof('\$_inversion_$ev'" "$dump/pattern-rules-off.p" &&
  ! grep -Fq "fof('\$_inversion_$ev\$" "$dump/pattern-rules-off.p" ||
  fail "$current (the dump with the switch unset)"

# The rules of ev, up to the names of the bound variables, are the same in
# every problem: the goal with and without the unrelated hypothesis, at 16
# and at 256 predictions, and the closure of ev.  The goal's problems hold
# the declaration of nat, the closure does not.
current=invariance
nat_decl="fof('\$_inversion_$dt.nat'"
inversion_records "$dump/pattern-rules-ev.p" "$ev" > "$scratch/reference"
[ "$(grep -c "fof('\\\$_inversion_$ev" "$scratch/reference")" -eq 3 ] ||
  fail "$current (the closure of ev has not its inverse and two rules)"
! grep -Fq "$nat_decl" "$dump/pattern-rules-ev.p" ||
  fail "$current (the closure of ev holds the declaration of nat)"
for problem in 16 16-extra 256 256-extra; do
  file=$dump/pattern-rules-$problem.p
  inversion_records "$file" "$ev" > "$scratch/again"
  diff -u "$scratch/reference" "$scratch/again" >&2 ||
    fail "$current (the rules of ev in $problem)"
  grep -Fq "$nat_decl" "$file" ||
    fail "$current (no declaration of nat in $problem)"
done
for problem in 16 256; do
  ! grep -Fq "fof('e', " "$dump/pattern-rules-$problem.p" &&
    grep -Fq "fof('e', " "$dump/pattern-rules-$problem-extra.p" ||
    fail "$current (the unrelated hypothesis e at $problem)"
done

echo "pattern rules assertions passed"
