#!/usr/bin/env bash
# Checks the output of inverse_shapes_transl.v ($1).  The output is split at
# the lines "inverse_shapes: <part> <declaration>" the file prints.
set -euo pipefail

all=$1
assert_context=inverse_shapes_transl
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

# Each marker line followed by the inverses of its part, up to fresh
# identifiers, is inverse_shapes_transl.expected: a family with no
# constructor has none, and each other family has one.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
expected=$here/inverse_shapes_transl.expected
awk 'index($0, "inverse_shapes: ") == 1 || index($0, "$_inversion_") == 1' \
  "$all" | canonical_ids line > "$scratch/inverses"
diff -u "$expected" "$scratch/inverses" >&2 ||
  fail "inverses (differ from $expected up to fresh identifiers)"

# The number of inverses of every family in every part: none for a family
# with no constructor, one for each other family.
awk '
  index($0, "inverse_shapes: ") == 1 {
    if (cur != "") print cur, count
    cur = substr($0, 17); count = 0; next
  }
  index($0, "$_inversion_") == 1 { count++ }
  END { if (cur != "") print cur, count }' "$scratch/inverses" |
  while read -r -a words; do
    count=${words[-1]}
    family=${words[-2]}
    case $family in
      False | Empty_set | edata | epred) want=0 ;;
      *) want=1 ;;
    esac
    [ "$count" -eq "$want" ] ||
      fail "${words[*]::${#words[@]}-1} (expected $want inverses; found $count)"
  done

# The names of the axioms that each family of <part> prints, each up to
# fresh identifiers, one per line after the family's name, sorted.
axiom_names() {
  awk -v part="inverse_shapes: $1 " '
    index($0, "inverse_shapes: ") == 1 {
      family = index($0, part) == 1 ? substr($0, length(part) + 1) : ""
      next
    }
    family != "" { print family, substr($0, 1, index($0, ": ") - 1) }' \
    "$all" | canonical_ids line | LC_ALL=C sort
}

# The simplified inverse is never supplemented by a second axiom: in each
# setting every family prints the axioms of the same names, as a multiset,
# with Hammer InversionSimplification set and unset.
for part in default guarded closure; do
  axiom_names "$part" > "$scratch/names-set"
  axiom_names "unsimplified $part" > "$scratch/names-unset"
  [ -s "$scratch/names-set" ] || fail "$part (no axiom)"
  diff -u "$scratch/names-set" "$scratch/names-unset" >&2 ||
    fail "$part (the axioms differ with Hammer InversionSimplification unset)"
done

# The inverse of <family> in <part>, up to fresh identifiers.
inverse() {
  local line
  line=$(awk -v start="inverse_shapes: $1 $2" '
    found { print; exit } $0 == start { found = 1 }' "$scratch/inverses")
  [ "${line#"\$_inversion_"}" != "$line" ] ||
    fail "$1 $2 (no inverse)"
  printf '%s\n' "$line"
}

# The consequent of <inverse>: the text after the antecedent <atom>, the
# family atom the last antecedent states, without the parentheses at its
# end, which close the formula.
consequent() {
  local rest=${1##*"$2)) @ "}
  [ "$rest" != "$1" ] || fail "consequent (no antecedent $2 in: $1)"
  printf '%s\n' "$rest" | sed -E 's/\)+$//'
}

# At stepv, ev, vec and fin nothing is solved: in every setting the inverse
# is the one with Hammer InversionSimplification unset.  Once the switch is
# set back, every inverse is the default one.
for family in stepv ev vec fin; do
  for part in default guarded closure; do
    [ "$(inverse "$part" "$family")" = \
      "$(inverse "unsimplified $part" "$family")" ] ||
      fail "$part $family (differs from the inverse with nothing solved)"
  done
done
for family in bool True tpred pparam pindex pbox rsym dindex pfirst evn odn \
              pchoice packet rep J cfam stepv ev vec fin lt2 evl K; do
  [ "$(inverse again "$family")" = "$(inverse default "$family")" ] ||
    fail "again $family (differs from the default inverse)"
done

i='var_0_$Anonymous_#1'
packet=$(inverse default packet)
forbid_text "packet: no equation of the index" "$packet" "($i = "
forbid_text "packet: no witness of the solved field" "$packet" "?[var_0_n_"
cons=$(consequent "$packet" "(inverse_shapes_transl.packet @ $i)")
require_text "packet: the guard of the solved field at the index" "$cons" \
  "(& @ ((\$HasType @ $i) @ Corelib.Init.Datatypes.nat))"
require_text "packet: the payload at the index" "$cons" \
  "(inverse_shapes_transl.P @ $i)"
require_text "packet: the spine at the index" "$cons" \
  "(((inverse_shapes_transl.pack @ $i) @ "

rep=$(inverse default rep)
require_text_count_exact "rep: one equation" "$rep" " = " 1
require_text "rep: the second index equals the first" "$rep" \
  "(var_1_\$Anonymous_#2 = $i)"
forbid_text "rep: no witness" "$rep" "?["

J=$(inverse default J)
forbid_text "J: no witness of the field solved by the second index" "$J" \
  "?[var_1_x_"
require_text "J: the guard of the solved field at the second index" "$J" \
  "((\$HasType @ var_1_\$Anonymous_#2) @ (inverse_shapes_transl.JB @ "
require_text "J: the residual keeps its witness" "$J" \
  "(var_0_i_#1 = (inverse_shapes_transl.jf @ var_0_n_#3))"
require_text "J: the witness of the residual" "$J" "?[var_0_n_#3 : \$Any]"

cfam=$(inverse default cfam)
require_text "cfam: the computed type at the solution, uncomputed" "$cfam" \
  "(inverse_shapes_transl.T @ $i))"

# The outer antecedent of the inverse of a data family follows the guard
# omission and its consequent does not.
for family in packet cfam; do
  guarded=$(inverse guarded "$family")
  default=$(inverse default "$family")
  [ "$guarded" != "$default" ] ||
    fail "$family (the guarded inverse equals the default one)"
  [ "$(consequent "$guarded" "(inverse_shapes_transl.$family @ $i)")" = \
    "$(consequent "$default" "(inverse_shapes_transl.$family @ $i)")" ] ||
    fail "$family (the guarded consequent differs from the default one)"
done

echo "inverse shapes translation assertions passed"
