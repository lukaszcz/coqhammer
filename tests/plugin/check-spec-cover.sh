#!/usr/bin/env bash
# Checks the output of spec_cover.v ($1) and the problem it dumps into the
# directory $2.  The output is split at the lines "spec_cover: <part>" the
# file prints, and the cover of a family within a part at the line
# "spec_cover <family>" the command prints: the positions, then a line per
# leaf, each but the root and an unvisited leaf followed by its rule, then
# the totals of the family.  A leaf line ends with the field "emit=yes" or
# "emit=no:<reason>".
set -euo pipefail

all=$1
dump=$2
assert_context=spec_cover
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

dt=Corelib.Init.Datatypes
zero="PCtor\\($dt\\.O; ; \\)"
v='var_[0-9]+_\$Anonymous_[0-9]+'
succ_re="PCtor\\($dt\\.S; ; PVar ($v)\\)"

# The part <part> of the output, in $scratch/<file>.
save_part() {
  select_section "$all" "spec_cover: " "$1"
  cp "$out" "$scratch/$2"
}

save_part families families
save_part "not eligible" ineligible
save_part "hidden constructor" hidden
save_part parameters parameters
save_part limits limits
save_part "refused split" refused
save_part "on demand" demand
save_part determinism determinism

# The lines of a cover after its first; any other line ends it.
cover_line='^(positions|leaf|rule|family|not eligible)[: ]'

# Point $out at the <n>th cover of <family> in the part in $scratch/<file>
# (the first when <n> is omitted).
cover() {
  local file=$1 family=$2 nth=${3:-1}
  current="$family in $file ($nth)"
  awk -v head="spec_cover $family" -v nth="$nth" -v line="$cover_line" '
    index($0, "spec_cover ") == 1 { inside = ($0 == head && ++k == nth); next }
    $0 !~ line { inside = 0 }
    inside' "$scratch/$file" > "$scratch/cover"
  [ -s "$scratch/cover" ] || fail "$current (not printed)"
  out=$scratch/cover
}

# The leaf lines of $out, the rules left out, without their emission.
leaves() {
  lines_with_prefix "leaf " | sed 's/ emit=.*$//'
}

# The emissions of the leaves of $out are the given ones, in order.
require_emits() {
  local actual
  actual=$(lines_with_prefix "leaf " | sed -n 's/.* emit=//p' | paste -sd'|')
  [ "$actual" = "$(IFS='|'; printf '%s' "$*")" ] ||
    fail "$current (emissions $actual, expected $*)"
}

# The leaf lines of $out are the given lines, in order, the targets of
# each matched as an extended regular expression.
require_leaves() {
  local actual=() wanted=("$@") i
  mapfile -t actual < <(leaves)
  [ "${#actual[@]}" -eq "${#wanted[@]}" ] ||
    fail "$current (${#actual[@]} leaves, expected ${#wanted[@]})"
  for i in "${!wanted[@]}"; do
    [[ ${actual[$i]} =~ ^${wanted[$i]}$ ]] ||
      fail "$current (leaf $((i + 1)): ${actual[$i]}; expected" \
        "${wanted[$i]})"
  done
}

# The leaf <n> of $out, its rule <n> lines below it.
leaf() {
  awk -v n="$1" 'index($0, "leaf " n " ") == 1' "$out"
}
rule() {
  awk -v n="$1" '
    index($0, "leaf " n " ") == 1 { take = 1; next }
    take { print; exit }' "$out"
}

# The value <key>=<value> of the line <line>.
field() {
  local line=$1 key=$2
  [[ " $line " =~ \ $key=([^ ]+)\  ]] || fail "$current (no $key in $line)"
  printf '%s\n' "${BASH_REMATCH[1]}"
}

# Every rule printed is closed.
open=$(open_rules < "$all")
[ -z "$open" ] || fail "rules with a free variable: $open"

# Every cover printed in every part: the charge on the totals line is the
# sum over the leaves that are visited and are not the root, those whose
# rules are emitted in the emitted charging mode, and is within the
# allowances; the root, alone, and an unvisited leaf have no rule and no
# charge; every other leaf has a rule.  The root's emission is "no:root".
mkdir "$scratch/printed"
awk -v dir="$scratch/printed" -v line="$cover_line" '
  index($0, "spec_cover ") == 1 { file = dir "/" (++k) }
  index($0, "spec_cover ") != 1 && $0 !~ line { file = "" }
  file != "" { print > file }' "$all"
for printed in "$scratch"/printed/*; do
  out=$printed
  current=$(head -n 1 "$printed")
  if grep -q '^not eligible: ' "$out"; then
    [ "$(wc -l < "$out")" -eq 2 ] || fail "$current (more than its reason)"
    continue
  fi
  read_unique_line "totals of $current" "family "
  totals=$unique_line
  emitted_only=no
  [[ $totals != *" charging=emitted" ]] || emitted_only=yes
  size=0
  clauses=0
  roots=0
  while read -r line; do
    if [[ $line == *"] root stop="* || $line == *"] unvisited stop="* ]]
    then
      roots=$((roots + 1))
      [[ $line == *" emit=no:root" ]] || fail "$current (emits a root)"
    elif [ "$emitted_only" = no ] || [[ $line == *" emit=yes" ]]; then
      size=$((size + $(field "$line" size)))
      clauses=$((clauses + $(field "$line" clauses)))
    fi
  done < <(lines_with_prefix "leaf ")
  if [ "$roots" -gt 0 ]; then
    [ "$(leaves | wc -l)" -eq 1 ] || fail "$current (a root among leaves)"
    forbid_line "rule of the root of $current" "rule "
    [ "$(field "$totals" size)" = 0/"$(field "$totals" size | cut -d/ -f2)" ]\
      || fail "$current (a charge without a candidate)"
  else
    [ "$(lines_with_prefix "rule " | wc -l)" -eq "$(leaves | wc -l)" ] ||
      fail "$current (a leaf without its rule)"
  fi
  charge=$(field "$totals" size)
  [ "${charge%/*}" -eq "$size" ] || fail "$current (size $charge, sum $size)"
  [ "${charge%/*}" -le "${charge#*/}" ] || fail "$current (size $charge)"
  charge=$(field "$totals" clauses)
  [ "${charge%/*}" -eq "$clauses" ] ||
    fail "$current (clauses $charge, sum $clauses)"
  [ "${charge%/*}" -le "${charge#*/}" ] || fail "$current (clauses $charge)"
done

# The covers of the families, the limits and the verdicts, up to the
# names of variables, are spec_cover.expected.
expected=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/spec_cover.expected
cat "$scratch/families" "$scratch/ineligible" "$scratch/hidden" \
    "$scratch/parameters" "$scratch/limits" "$scratch/refused" |
  canonical_names > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "covers (differ from $expected up to the names of variables)"

z="\\[PCtor\\($dt\\.O; ; \\)\\]"
s1="PCtor\\($dt\\.S; ; "
cand='eliminated=[0-9]+ solved=[0-9]+ dependent=no size=[0-9]+ clauses=[0-9]+'
done_='stop=no demand'
d='spec_defs\.'
c='spec_cover\.'

# ev: a leaf at O, one at S(O) with no survivor, one at S(S(k)) with evSS,
# its field n solved by k: the rule states ev(k) with no witness, and no
# $True after it.  The rule at O states nothing and is not emitted; the
# other two are.
cover families spec_defs.ev
require_leaves \
  "leaf 1 $z survivors=spec_defs\\.ev0 eliminated=1 solved=0 .* $done_" \
  "leaf 2 \\[${s1}$zero\\)\\] survivors=- eliminated=2 .*" \
  "leaf 3 \\[${s1}$succ_re\\)\\] survivors=${d}evSS eliminated=1 solved=1 .*"
[[ $(leaf 3) =~ PVar\ ($v) ]] && k=${BASH_REMATCH[1]}
require_text "n := k in $current" "$(rule 3)" "(spec_defs.ev @ $k)"
[[ $(rule 3) != *'?['* && $(rule 3) != *'$True'* ]] ||
  fail "$current (a witness or \$True at S(S(k)))"
require_emits "no:says nothing" yes yes
[[ $(rule 2) == "rule (~ @ (spec_defs.ev @ ($dt.S @ $dt.O)))" ]] ||
  fail "$current (rule at S(O): $(rule 2))"
# The leaf at O is charged: the totals are the three leaves'.
[ "$(field "$(leaf 1)" size)" -eq 7 ] || fail "$current (charge at O)"
require_exact_line "totals of $current" "family " \
  "family size=37/148 clauses=4/12 work=101/16384 depth=2 charging=conservative"

# fin: no survivor at O; at S(k) both, the predecessor field of each solved.
cover families spec_defs.fin
require_leaves \
  "leaf 1 $z survivors=- eliminated=2 solved=0 .* $done_" \
  "leaf 2 \\[$succ_re\\] survivors=${d}F1,${d}FS eliminated=0 solved=2 .*"

# vec: the length is split, the parameter A is no target.
cover families spec_defs.vec
require_line_matching "positions of $current" "positions: " \
  "^positions: data$"
require_leaves \
  "leaf 1 $z survivors=spec_defs\\.vnil $cand $done_" \
  "leaf 2 \\[$succ_re\\] survivors=spec_defs\\.vcons eliminated=1 solved=1 .*"

# A type index and a term index: the type position stays the variable of
# the root, the term position is split.
cover families spec_cover.tyterm
require_exact_line "positions of $current" "positions: " \
  "positions: type index, data"
require_leaves \
  "leaf 1 \\[PVar ($v); $zero\\] survivors=spec_cover\\.tt0 .*" \
  "leaf 2 \\[PVar ($v); $succ_re\\] survivors=spec_cover\\.tt1 .*"
[ "$(leaves | sed -E 's/^leaf [0-9]+ \[PVar ([^;]+);.*/\1/' | sort -u |
     wc -l)" -eq 1 ] || fail "$current (the type position specialized)"
# Only type indices: the root alone.
cover families spec_cover.tyonly
require_exact_line "positions of $current" "positions: " \
  "positions: type index"
require_leaves "leaf 1 \\[PVar $v\\] root stop=no demand"
# A position typed by a parameter is not stable and not split.
cover families spec_cover.mixed
require_exact_line "positions of $current" "positions: " \
  "positions: not stable, data"
require_leaves "leaf 1 \\[PVar ($v); $zero\\] .*" \
  "leaf 2 \\[PVar ($v); $succ_re\\] survivors=- .*"
[[ $(leaf 1) == *"[PVar ${BASH_REMATCH[1]}; "* ]] ||
  fail "$current (the unstable position specialized)"

# An index type that is indexed, fin (S n), is not split; nor is one with
# a constructor hidden from the search, which is split when it is not.
cover families spec_cover.onf
require_leaves "leaf 1 \\[PVar $v\\] root stop=no demand"
cover families spec_cover.oncol
require_leaves \
  "leaf 1 \\[PCtor\\(spec_cover\\.hred; ; \\)\\] survivors=${c}onred .*" \
  "leaf 2 \\[PCtor\\(spec_cover\\.hblue; ; PVar $v\\)\\] survivors=- .*"
cover hidden spec_cover.oncol
require_leaves "leaf 1 \\[PVar $v\\] root stop=no demand"

# A wide judgment: one leaf per constructor, each surviving alone there.
cover families spec_cover.ok10
expected_leaves=()
for i in 1 2 3 4 5 6 7 8 9 10; do
  head="leaf $i \\[PCtor\\(spec_cover\\.k$i; ; PVar $v\\)\\]"
  expected_leaves+=(
    "$head survivors=spec_cover\\.o$i eliminated=9 solved=1 .* $done_")
done
require_leaves "${expected_leaves[@]}"

# Constructors that survive in many leaves: within the size allowance
# every position is split, one leaf for each choice of O or S at each; at
# 0, 0, 0 every constructor survives and the rule is not emitted, at
# S(a), S(b), S(c) only td.  The size allowance refuses a split of tri
# among the limits.
cover families spec_cover.tri
expected_leaves=()
for i in 1 2 3 4 5 6 7 8; do
  expected_leaves+=("leaf $i .* $done_")
done
require_leaves "${expected_leaves[@]}"
require_line_matching "the leaf at 0, 0, 0 in $current" "leaf 1 " \
  "^leaf 1 \\[$zero; $zero; $zero\\] survivors=${c}ta,${c}tb,${c}tc,${c}td "
require_line_matching "the leaf at S, S, S in $current" "leaf 8 " \
  "^leaf 8 \\[$succ_re; $succ_re; $succ_re\\] survivors=${c}td "
require_emits "no:no simplification" yes yes yes yes yes yes yes

# Not eligible, with the reason.
out=$scratch/ineligible
current="not eligible"
for verdict in "$dt.bool:enum" "spec_cover.possub:subset" \
               "spec_cover.emptyt:empty" "$dt.nat:no index" \
               "spec_cover.onpar:no stable index" \
               "spec_cover.onj:no stable index" \
               "spec_defs.f:not an inductive" \
               "spec_cover.hidden_ind:not an inductive"; do
  grep -A1 -Fx "spec_cover ${verdict%%:*}" "$out" |
    grep -Fxq "not eligible: ${verdict#*:}" ||
    fail "$current (expected ${verdict%%:*}: ${verdict#*:})"
done
forbid_line "an error for a name that is no inductive" "Hammer error: "

# Indices of a type at a parameter, with the guards omitted and with them
# stated.  The patterns are at the family's parameter, the rules closed.
a="var_[0-9]+_A_[0-9]+"
nil_a="PCtor\\($dt\\.nil; $a; \\)"
cons_a="PCtor\\($dt\\.cons; $a; "
cons_l="PCtor\\($dt\\.cons; \\($dt\\.list @ $a\\); "
cons_n="PCtor\\($dt\\.cons; $dt\\.nat; "
for nth in 1 2; do
  # lst: nil meets lnil, with nothing left to state; the tail of cons x l
  # is split, cons x nil meets nothing, and cons x (cons y t) meets lcons,
  # its fields solved, the equation y = x left.
  cover parameters spec_cover.lst "$nth"
  require_leaves \
    "leaf 1 \\[$nil_a\\] survivors=${c}lnil eliminated=1 solved=0 .*" \
    "leaf 2 \\[${cons_a}PVar $v, $nil_a\\)\\] survivors=- .*" \
    "leaf 3 \\[${cons_a}PVar $v, ${cons_a}PVar $v, PVar $v\\)\\)\\] \
survivors=${c}lcons eliminated=1 solved=2 .*"
  [[ $(rule 1) == *" @ \$True)"* && $(rule 1) != *" = "* ]] ||
    fail "$current (a residual at nil: $(rule 1))"
  [[ $(leaf 3) =~ ^leaf\ 3\ \[${cons_a}PVar\ ($v),\ ${cons_a}PVar\ ($v), ]]
  require_text "residual at cons in $current" "$(rule 3)" \
    "(${BASH_REMATCH[2]} = ${BASH_REMATCH[1]})"
  # nodupl: cons a l meets nd1 with both fields solved, and is not split.
  cover parameters spec_cover.nodupl "$nth"
  require_leaves \
    "leaf 1 \\[$nil_a\\] survivors=${c}nd0 .* $done_" \
    "leaf 2 \\[${cons_a}PVar $v, PVar $v\\)\\] \
survivors=${c}nd1 eliminated=1 solved=2 .* $done_"
  # llst and lnat: the head of a cons is split, at list A and at nat; the
  # tail of a cons at the head of llst would be split beyond the depth.
  cover parameters spec_cover.llst "$nth"
  require_leaves "leaf 1 .*" \
    "leaf 2 \\[${cons_l}$nil_a, PVar $v\\)\\] survivors=- .*" \
    "leaf 3 \\[${cons_l}${cons_a}.*\\] \
survivors=${c}ll1 eliminated=1 solved=2 .* stop=depth"
  cover parameters spec_cover.lnat "$nth"
  require_leaves "leaf 1 .*" \
    "leaf 2 \\[${cons_n}$zero, PVar $v\\)\\] survivors=- .*" \
    "leaf 3 \\[${cons_n}$succ_re, PVar $v\\)\\] \
survivors=${c}ln1 eliminated=1 solved=2 .* $done_"
done

# The limits.  Each change prints all of them; the last command of the
# file sets none after the last line printed, which shows the defaults.
out=$all
current=limits
defaults="spec limits: depth=2 family_size_factor=4 family_clause_factor=4"
defaults="$defaults cover_work=16384 charge_skipped=1 hyp_survivors=2"
defaults="$defaults hyp_work=4096 hyp_size=4096 hyp_clause_factor=4"
defaults="$defaults hyp_clause_cap=256"
[ "$(lines_with_prefix "spec limits: " | tail -n 1)" = "$defaults" ] ||
  fail "$current (the defaults are not restored)"
source_v=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/spec_cover.v
[[ $(grep -v '^[[:space:]]*$' "$source_v" | tail -n 1) == \
   "Hammer_spec_limits "* ]] ||
  fail "$current (the last command of $source_v prints no limits)"
out=$scratch/limits
mapfile -t errors < <(lines_with_prefix "Hammer error: ")
[ "${#errors[@]}" -eq 3 ] || fail "$current (${#errors[@]} errors)"
# Depth 1: the leaf at S(n) is not split again.
cover limits spec_defs.ev 1
require_leaves "leaf 1 $z .*" "leaf 2 \\[$succ_re\\] .* stop=depth"
at_succ=$(field "$(leaf 2)" clauses)
# The charge: at the clause allowance 6, ev is split twice, its charge 4:
# the clauses of S(n), at depth 1, are taken out before those of S(O) and
# S(S(k)) are put in; beside them, the charge would be over 6.
cover limits spec_defs.ev 2
require_leaves "leaf 1 .*" "leaf 2 .*" "leaf 3 .* stop=no demand"
require_exact_line "totals of $current" "family " \
  "family size=37/148 clauses=4/6 work=101/16384 depth=2 charging=conservative"
[ $((4 + at_succ)) -gt 6 ] ||
  fail "$current (fits with the charge of S(n) left in)"
# The size allowance: at once the size of the inverse, the root of ev and
# of tri stays alone; at twice, tri is split at its first position, the
# split of the child at S(a) is refused and the child at 0 is split to the
# end; the ten leaves of the wide judgment fit.
cover limits spec_defs.ev 3
require_leaves "leaf 1 \\[PVar $v\\] root stop=size"
cover limits spec_cover.tri 1
require_leaves "leaf 1 \\[PVar $v; PVar $v; PVar $v\\] root stop=size"
cover limits spec_cover.tri 2
require_leaves "leaf 1 \\[$succ_re; PVar $v; PVar $v\\] .* stop=size" \
  "leaf 2 \\[$zero; $zero; $zero\\] .* $done_" "leaf 3 \\[$zero; .* $done_" \
  "leaf 4 \\[$zero; .* $done_" "leaf 5 \\[$zero; .* $done_"
cover limits spec_cover.ok10
[ "$(leaves | grep -c 'stop=no demand$')" -eq 10 ] ||
  fail "$current (not every constructor in a leaf of its own)"
# The work: the walk stops in the split of S(n), whose first child, at O,
# is charged and built, and the visit of that child, charged before it,
# would go over the limit; the split is refused and the child dropped.
cover limits spec_defs.ev 4
require_leaves "leaf 1 $z .* $done_" "leaf 2 \\[$succ_re\\] .* stop=work"
require_line_matching "work of $current" "family " " work=58/60 "
# Within less than the work of its visit the root is not visited.
cover limits spec_defs.ev 5
require_leaves "leaf 1 \\[PVar $v\\] unvisited stop=work"
require_line_matching "work of $current" "family " " work=0/5 "
# The emitted mode makes the same cover and charges only the rules that
# are emitted, those at S(O) and S(S(k)), not the one at O.
cover limits spec_defs.ev 6
require_leaves "leaf 1 $z .* $done_" "leaf 2 .* $done_" "leaf 3 .* $done_"
require_emits "no:says nothing" yes yes
require_line_matching "mode of $current" "family " \
  "^family size=30/148 clauses=3/12 .* charging=emitted$"

# The children of the split of ond translate the lift of a function: the
# leaf below the split is side, and its rule is not emitted; where the size
# allowance refuses the split, the root stays alone.
cover refused spec_cover.ond 1
require_emits "no:side axiom"
cover refused spec_cover.ond 2
require_leaves "leaf 1 \\[PVar $v\\] root stop=size"

# On demand: a dump of a goal over ev and vec computes no cover, the
# diagnostic one, and asking again one from the cache.
out=$scratch/demand
current="on demand"
mapfile -t counts < <(lines_with_prefix "covers=")
[ "${#counts[@]}" -eq 4 ] || fail "$current (${#counts[@]} counts)"
[ "${counts[*]:1}" = "$(cover_stats 0 1 0)" ] ||
  fail "$current (${counts[*]})"
[ -s "$dump/spec-cover.p" ] || fail "$current (no problem dumped)"

# Determinism: ev computed cold, from the cache, and again after the caches
# are cleared and other families computed first is the same up to the names
# of variables, and the cover of the families part; each use has binders of
# its own.  Three covers are computed, the second ev is the cached one.
cover families spec_defs.ev
canonical_names < "$out" > "$scratch/reference"
for nth in 1 2 3; do
  cover determinism spec_defs.ev "$nth"
  canonical_names < "$out" > "$scratch/again"
  diff -u "$scratch/reference" "$scratch/again" >&2 ||
    fail "$current (differs from the first cover)"
  grep -Eo "$v" "$out" | sort -u > "$scratch/names-$nth"
done
[ -z "$(comm -12 "$scratch/names-1" "$scratch/names-2")" ] ||
  fail "determinism (the cached cover shares a variable with the first)"
out=$scratch/determinism
current=determinism
require_exact_line "covers computed" "covers=" "$(cover_stats 4)"

echo "spec cover assertions passed"
