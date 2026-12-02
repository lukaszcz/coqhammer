#!/usr/bin/env bash
# Checks the output of pattern_rules_data.v ($1) and the problems it dumps
# into the directory $2.  The output is split at the lines
# "pattern_rules: <part>" the file prints.  Hammer_transl prints an axiom a
# line, "<name>: <formula>"; a rule at a pattern is named
# $_inversion_<family>$<n>, n the ordinal of its leaf.
set -euo pipefail

all=$1
dump=$2
assert_context=pattern_rules_data
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
expected=$here/pattern_rules_data.expected
marker="pattern_rules: "
c=pattern_rules_data
vec=spec_defs.vec
fin=spec_defs.fin
dt=Corelib.Init.Datatypes
transl_parts=(fresh off on guarded closure)

for part in "${transl_parts[@]}" skipped conservative emitted stats; do
  save_rule_part "$all" "$marker" "$part"
done

# The rules, the covers and the markers of the parts that print them, up to
# fresh identifiers, are pattern_rules_data.expected.
pinned_rules "$marker" fresh guarded closure skipped conservative emitted \
  > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "rules (differ from $expected up to fresh identifiers)"

# Off by default, before anything is translated.
out=$all
current=default
require_exact_line "the default of the switch" "Hammer DataPatternRules" \
  "Hammer DataPatternRules is off"

# Every rule is closed, and its family has exactly one generic inverse,
# printed before its rules.
for part in "${transl_parts[@]}"; do
  require_rules_after_inverse "$part"
done

# The rules emitted, by family: vec and fin at O and at S(k), and no leaf
# of depth two; pv, dm, H, Wl and Ws at both leaves; tree, fan and fan_all
# at O alone, the occurrence of their leaf at S(k) in a field's type that
# its guard is no typing atom of; grow at O alone, its typing atom at
# S(S(k)) in its leaf at S(k); tyt at both leaves of its number; D at O
# and at S(S(k)), where no constructor survives; and none for tyd, indexed
# by a type alone, for W, Wi, Wd, Wp and Wm, which are not split, for dnd,
# whose leaf states a lift of its own, for the subset pos and the
# enumerations col and indexed, and for the Prop-sorted pm and ev, whose
# switch is unset; dg at its three leaves, the one at tg1 n O stating
# n > 0, and Dtb at its three, in every guard setting.
for part in fresh on; do
  current=$part
  for check in "$vec:$vec\$1 $vec\$2" "$fin:$fin\$1 $fin\$2" \
               "$c.pv:$c.pv\$1 $c.pv\$2" "$c.dm:$c.dm\$1 $c.dm\$2" \
               "$c.H:$c.H\$1 $c.H\$2" "$c.Wl:$c.Wl\$1 $c.Wl\$2" \
               "$c.Ws:$c.Ws\$1 $c.Ws\$2" "$c.tree:$c.tree\$1" \
               "$c.fan:$c.fan\$1" "$c.fan_all:$c.fan_all\$1" \
               "$c.grow:$c.grow\$1" "$c.tyt:$c.tyt\$1 $c.tyt\$2" \
               "$c.D:$c.D\$1 $c.D\$3" "$c.tyd:" "$c.W:" "$c.Wi:" \
               "$c.Wd:" "$c.Wp:" "$c.Wm:" "$c.dnd:" "$c.pos:" "$c.col:" \
               "$c.indexed:" "$c.pm:" "spec_defs.ev:" \
               "$c.dg:$c.dg\$1 $c.dg\$2 $c.dg\$3" \
               "$c.Dtb:$c.Dtb\$1 $c.Dtb\$2 $c.Dtb\$3"; do
    family=${check%%:*}
    want=${check#*:}
    want=${want//$c./\$_inversion_$c.}
    want=${want//spec_defs./\$_inversion_spec_defs.}
    got=$(rule_names "$part" "$family")
    [ "$got" = "$want" ] ||
      fail "$part (rules of $family: $got; expected $want)"
  done
done

for part in guarded closure; do
  current=$part
  for family in dg Dtb; do
    [ "$(rule_names "$part" "$c.$family")" = "\$_inversion_$c.$family\$1 \
\$_inversion_$c.$family\$2 \$_inversion_$c.$family\$3" ] ||
      fail "$part (rules of $family: $(rule_names "$part" "$c.$family"))"
  done
done

# The proof of n > 0 in the rule of dg at tg1 n O: a conjunct with the
# guards omitted, before the equation of the spine dg1(n), which has no
# slot for it; a premise after the guard of n, before the atom, with them
# stated.
n='var_0_n_#1'
positive="((Corelib.Init.Peano.gt @ $n) @ $dt.O)"
rule=$(formula on "\$_inversion_$c.dg\$2" | canonical_ids line)
[[ $rule == *"((& @ $positive) @ (var_"*" = ($c.dg1 @ $n)))))))" ]] ||
  fail "on (the rule of dg at tg1 n O: $rule)"
rule=$(formula guarded "\$_inversion_$c.dg\$2" | canonical_ids line)
[[ $rule == *"(((=> @ ((\$HasType @ $n) @ $dt.nat)) @ ((=> @ $positive) @ \
((=> @ ((\$HasType @ var_"*") @ ($c.dg @ "* ]] ||
  fail "guarded (the rule of dg at tg1 n O: $rule)"
# With the guards closed the proof p is bound after n, its guard
# HasType(p, n > 0) a premise of the rules at tg1 n O and tg1 n (S k).
p='var_1_$Anonymous_#2'
closed="![$n : \$Any]: (((=> @ ((\$HasType @ $n) @ $dt.nat)) @ \
![$p : \$Any]: (((=> @ ((\$HasType @ $p) @ $positive)) @ "
for nth in 2 3; do
  rule=$(formula closure "\$_inversion_$c.dg\$$nth" | canonical_ids line)
  [[ $rule == "$closed"* ]] ||
    fail "closure (the rule $nth of dg: $rule)"
done

# The rule of <name> in the part <part>, its variables renumbered.
canonical_rule() {
  formula "$1" "$2" | canonical_names
}

# vec at O: X = vnil(A).  At S(k), with the guards omitted, the consequent
# states Nat(k), the guards of the fields x and u, and the equation of X
# with the spine; with them stated, Type(A) and Nat(k) are premises before
# the atom.
a='var_var_#1_A_#2_#3'
k='var_#1_$Anonymous_#4'
x='var_var_X#5_#6_#7'
y='var_var_var_#8_$Anonymous_#9_#10_#11'
u='var_var_var_#12_$Anonymous_#13_#14_#15'
nat="((\$HasType @ $k) @ $dt.nat)"
atom="((\$HasType @ $x) @ (($vec @ $a) @ ($dt.S @ $k)))"
spine="($x = ((((spec_defs.vcons @ $a) @ $k) @ $y) @ $u))"
fields="?[$y : \$Any]: (((& @ ((\$HasType @ $y) @ $a)) @ ?[$u : \$Any]: \
(((& @ ((\$HasType @ $u) @ (($vec @ $a) @ $k))) @ $spine)))))"
binders="![$a : \$Any]: (![$k : \$Any]: (![$x : \$Any]: ("
for part in fresh on; do
  current=$part
  rule=$(canonical_rule "$part" "\$_inversion_$vec\$2")
  [ "$rule" = "$binders((=> @ $atom) @ ((& @ $nat) @ $fields))))" ] ||
    fail "$part (the rule of vec at S(k): $rule)"
  rule=$(canonical_rule "$part" "\$_inversion_$vec\$1")
  [[ $rule == *"((\$HasType @ var_var_X"*") @ (($vec @ "*") @ $dt.O))) @ \
(var_var_X"*" = (spec_defs.vnil @ var_var_"*"))))" ]] ||
    fail "$part (the rule of vec at O: $rule)"
done
current=guarded
type="((\$HasType @ $a) @ Type)"
rule=$(canonical_rule guarded "\$_inversion_$vec\$2")
[ "$rule" = "$binders((=> @ $type) @ ((=> @ $nat) @ ((=> @ $atom) @ \
$fields)))))" ] || fail "$current (the rule of vec at S(k): $rule)"

# fin at O: ~HasType(X, fin(O)) in every setting.  At S(k) both constructors
# survive, their predecessor fields solved: Nat(k) and the disjunction of
# X = F1(k) and of X = FS(k, y) with the guard of y.
for part in on guarded closure; do
  current=$part
  rule=$(body "$(formula "$part" "\$_inversion_$fin\$1")")
  [[ $rule =~ ^\(~\ @\ \(\(\$HasType\ @\ var_[^\ ]*\)\ @\ \($fin\ @\ \
$dt\.O\)\)\)$ ]] || fail "$part (the rule of fin at O: $rule)"
  rule=$(formula "$part" "\$_inversion_$fin\$2")
  for piece in "(spec_defs.F1 @ var_" "((spec_defs.FS @ var_" \
               "@ ($fin @ var_"; do
    [[ $rule == *"$piece"* ]] || fail "$part (fin at S(k) lacks $piece)"
  done
done
rule=$(formula on "\$_inversion_$fin\$2")
[[ $rule == *"@ ((& @ ((\$HasType @ var_"*") @ $dt.nat)) @ ((| @ "* ]] ||
  fail "on (the rule of fin at S(k) does not state Nat(k): $rule)"

# The proof field of pvS: the payload le(O, k) is a conjunct of the rule at
# S(k), and the spine pvS(k, u) has no slot for it; dmS's payload pm(k)
# likewise.  tyt states the equation of its type index at each leaf.
current=on
rule=$(formula on "\$_inversion_$c.pv\$2")
[[ $rule == *"((& @ ((Corelib.Init.Peano.le @ $dt.O) @ var_"* &&
   $rule =~ \(\($c\.pvS\ @\ var_[^\ ]*\)\ @\ var_[^\ ]*\)\)+$ ]] ||
  fail "$current (the rule of pv at S(k): $rule)"
rule=$(formula on "\$_inversion_$c.dm\$2")
[[ $rule == *"((& @ ($c.pm @ var_"* &&
   $rule =~ \($c\.dmS\ @\ var_[^\ ]*\)\)+$ ]] ||
  fail "$current (the rule of dm at S(k): $rule)"
for check in 1:nat 2:bool; do
  [[ $(formula on "\$_inversion_$c.tyt\$${check%%:*}") == \
       *" = $dt.${check#*:})) @ "* ]] ||
    fail "$current (the rule of tyt at leaf ${check%%:*})"
done

# The translation with the switch set states no axiom that it does not
# state with it unset but the rules: the axioms of the bundles of every
# family translated, dnd's, whose leaf is side, included, are the same,
# rules left out, up to fresh identifiers.
require_only_rules_added off on

# Set, unset and set again in one process gives the translation of the
# first use of the process.
require_first_translation fresh on

# The charging modes give vec and fin the same cover.
current="charging modes"
for family in "$vec" "$fin"; do
  [ "$(cover_of conservative "$family")" = "$(cover_of emitted "$family")" ] ||
    fail "$current (the cover of $family differs)"
done

# Why the leaves are skipped or not split: the occurrences of tree, fan
# and fan_all at S(k) are in a field's type that their guard is no typing
# atom of, and that of grow, a typing atom, does not descend; the leaf of
# dnd adds a lift; D at S(O) eliminates nothing and solves nothing; W, Wf,
# Wi, Wd, Wp and Wm, a field of whose constructor may be a proof at an
# instance of their index, are not split there, and tyd, indexed by a type
# alone, is not split; pos is a subset, and col and indexed enumerations.
current=skipped
for check in "$c.tree:2:recursion" "$c.fan:2:recursion" \
             "$c.fan_all:2:recursion" "$c.grow:2:recursion" \
             "$c.dnd:1:side axiom" "$c.D:2:no simplification"; do
  family=${check%%:*}
  reason=${check#*:}
  cover_of skipped "$family" |
    grep -q "^leaf ${reason%%:*} .* emit=no:${reason#*:}$" ||
    fail "$current (leaf ${reason%%:*} of $family not skipped for \
${reason#*:})"
done
for family in "$c.W" "$c.Wf" "$c.Wi" "$c.Wd" "$c.Wp" "$c.Wm" \
              "$c.tyd"; do
  [ "$(cover_of skipped "$family" | grep -c '^leaf ')" -eq 1 ] &&
    cover_of skipped "$family" | grep -q '^leaf 1 .* root stop=no demand ' ||
    fail "$current ($family split)"
done
for check in "$c.pos:subset" "$c.col:enum" "$c.indexed:enum"; do
  cover_of skipped "${check%%:*}" | grep -qx "not eligible: ${check#*:}" ||
    fail "$current (${check%%:*} not ${check#*:})"
done

# The covers computed: none for a goal over vec with the switch unset;
# with it set alone none for the closure of ev and one for that of vec;
# with Hammer PredicatePatternRules set alone none for the closure of vec.
out=$scratch/stats
current=stats
mapfile -t counts < <(lines_with_prefix "covers=")
[ "${counts[*]:1}" = "$(cover_stats 0 0 1 0)" ] ||
  fail "$current (${counts[*]})"
for problem in off pred; do
  grep -Fq "fof('\$_inversion_$vec'" "$dump/data-rules-$problem.p" &&
    ! grep -Fq "fof('\$_inversion_$vec\$" "$dump/data-rules-$problem.p" ||
    fail "$current (the dump of data-rules-$problem)"
done

# The rules of vec, up to the names of the bound variables, are the same in
# every problem: the goal with and without the unrelated hypothesis, at 16
# and at 256 predictions, the closure of vec, and the goals over vec at a
# proposition.  The goal's problems hold the declaration of nat, the
# closure does not.
current=invariance
nat_decl="fof('\$_inversion_$dt.nat'"
inversion_records "$dump/data-rules-vec.p" "$vec" > "$scratch/reference"
[ "$(grep -c "fof('\\\$_inversion_$vec" "$scratch/reference")" -eq 3 ] ||
  fail "$current (the closure of vec has not its inverse and two rules)"
! grep -Fq "$nat_decl" "$dump/data-rules-vec.p" ||
  fail "$current (the closure of vec holds the declaration of nat)"
for problem in 16 16-extra 256 256-extra closed-on hyp-on; do
  file=$dump/data-rules-$problem.p
  inversion_records "$file" "$vec" > "$scratch/again"
  diff -u "$scratch/reference" "$scratch/again" >&2 ||
    fail "$current (the rules of vec in $problem)"
  grep -Fq "$nat_decl" "$file" ||
    fail "$current (no declaration of nat in $problem)"
done
for problem in 16 256; do
  ! grep -Fq "fof('e', " "$dump/data-rules-$problem.p" &&
    grep -Fq "fof('e', " "$dump/data-rules-$problem-extra.p" ||
    fail "$current (the unrelated hypothesis e at $problem)"
done

# Families at proposition instances.  vec (a = a) renders the closed proof
# in the slot of its parameter's type erased, vcons$a3, which no axiom of
# vec states: its rules state the spine vcons$a4 of the declaration, at
# its formal parameter, as its generic inverse does.  W, Wf and Wi keep
# their generic inverses, which state wrap, wrapf and wrapi with the field
# of the index's type and without it, and have no rule.  With the switch
# unset, the generic inverses of vec, W, Wf and Wi are those with it set.
current=instances
erased=cspec__defs_2evcons___24a3
grep -Fq "$erased(" "$dump/data-rules-closed-on.p" ||
  fail "$current (no erased slot in the problem: the check sees nothing)"
! grep -F "fof('\$_inversion_$vec" "$dump/data-rules-closed-on.p" |
  grep -Fq "$erased" || fail "$current (an axiom of vec states $erased)"
for check in W:wrap Wf:wrapf Wi:wrapi; do
  family=${check%%:*}
  wrap=${check#*:}
  inverse=$(inversion_records "$dump/data-rules-hyp-on.p" "$c.$family'")
  [ -n "$inverse" ] &&
    ! grep -Fq "fof('\$_inversion_$c.$family\$" "$dump/data-rules-hyp-on.p" ||
    fail "$current ($family has rules or no generic inverse)"
  for arity in a1 a2; do
    [[ $inverse == *"cpattern__rules__data_2e${wrap}___24$arity("* ]] ||
      fail "$current (the inverse of $family does not state $wrap\$$arity)"
  done
done
for check in "closed:$vec'" "hyp:$vec'" "hyp:$c.W'" "hyp:$c.Wf'" \
             "hyp:$c.Wi'" "mixed:$c.D'" "mixed:$c.indexed'"; do
  problem=${check%%:*}
  family=${check#*:}
  [ "$(inversion_records "$dump/data-rules-$problem-off.p" "$family")" = \
    "$(inversion_records "$dump/data-rules-$problem-on.p" "$family")" ] ||
    fail "$current (the generic inverse of $family in $problem)"
done

# D and indexed, each at nat and at True in one goal, with the switch set.
# The goal renders ds at both with three arguments, I among them at True,
# and mk with two at nat and with one at True.  The problem states the
# rules D$1 and D$3 of D alone, which state no ds, and a generic inverse of
# D that states ds with three arguments only; it states no rule of indexed,
# and a generic inverse of indexed that states mk with two arguments only.
file=$dump/data-rules-mixed-on.p
for piece in "ds___24a3(cCorelib_2eInit_2eDatatypes_2enat," \
             "ds___24a3(c_24True,cCorelib_2eInit_2eLogic_2eI," \
             "mk___24a2(cCorelib_2eInit_2eDatatypes_2enat," \
             "mk___24a1(c_24True)"; do
  grep -Fq "cpattern__rules__data_2e$piece" "$file" ||
    fail "$current (the mixed goal does not render $piece)"
done
for check in "D:1 3:ds:a3" "indexed::mk:a2"; do
  IFS=: read -r family want ctor arity <<< "$check"
  rules=$(grep -F "fof('\$_inversion_$c.$family\$" "$file" || true)
  got=$(printf '%s\n' "$rules" |
        sed -nE "s/^fof\('[^']*\\\$([0-9]+)'.*/\1/p" | tr '\n' ' ')
  [ "${got% }" = "$want" ] ||
    fail "$current (the rules of $family in mixed: ${got% }; expected $want)"
  [[ $rules != *"_2e$ctor"* ]] ||
    fail "$current (a rule of $family states $ctor)"
  arities=$(grep -F "fof('\$_inversion_$c.$family'" "$file" |
            grep -o "_2e${ctor}___24a[0-9]*" | sort -u)
  [ "$arities" = "_2e${ctor}___24$arity" ] ||
    fail "$current (the generic inverse of $family states $arities)"
done

# The problem of a goal over dg, Dtb and dnd with the switch set differs
# from the one with it unset by the rules alone, with the guards omitted
# and stated: their records have the same names up to fresh numbers, the
# rules left out.
current="whole problems"
for setting in "" guarded-; do
  off=$dump/data-rules-goal-${setting}off.p
  on=$dump/data-rules-goal-${setting}on.p
  diff -u <(record_names "$off") <(record_names "$on") >&2 ||
    fail "$current (${setting}on states more than the rules)"
  for family in dg Dtb; do
    grep -Fq "fof('\$_inversion_$c.$family\$" "$on" ||
      fail "$current (no rule of $family in ${setting}on)"
  done
done

# The file sets every limit it changes back to its default.
require_spec_limits_restored "$all"

echo "data pattern rules assertions passed"
