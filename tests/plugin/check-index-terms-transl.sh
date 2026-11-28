#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the output of index_terms_transl.v ($1).  The output is split at
# the lines "index_terms: <part> <declaration>" the file prints: the part
# "on" is translated with the switches at their defaults, "nomutual" with
# Hammer MutualFixpoints unset, "off" with Hammer IndexTerms unset,
# "unsimplified-off" with Hammer InversionSimplification unset as well,
# "unsimplified" with Hammer InversionSimplification alone unset, and
# "again" with both set again in the same process.
set -euo pipefail

all=$1
assert_context=index_terms_transl
bundle_marker='index_terms: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=index_terms_transl
D=Corelib.Init.Datatypes
N=Corelib.Init.Nat
S=$D.S
O=$D.O
# The binders of an inversion axiom up to fresh identifiers: the index of a
# family with no parameter, and its constructor's first two fields.
i='var_0_$Anonymous_#1'
n='var_0_n_#3'
mm='var_1_m_#4'
# The first two fields of a constructor in its applied typing axiom.
n1='var_0_n_#1'
m2='var_1_m_#2'

# Sets line to the one axiom <name> of the bundle of <part> <declaration>,
# up to fresh identifiers.
read_axiom() {
  bundle "$1" "$2"
  read_unique_line "$current axiom $3" "$3: "
  line=$(printf '%s\n' "$unique_line" | canonical_ids line)
}

# The axiom <name> of the bundle of <part> <declaration> holds the text
# <fragment>, up to fresh identifiers.
require_fragment() {
  read_axiom "$1" "$2" "$3"
  case "$line" in
    *"$4"*) ;;
    *) fail "$current (expected $3 to hold, up to fresh identifiers: $4; found: $line)" ;;
  esac
}

# The bundle of <part> <declaration> mentions no fresh fixpoint symbol.
forbid_fresh_fix() {
  bundle "$1" "$2"
  ! grep -q '\$_fix_' "$out" ||
    fail "$current (a fresh fixpoint symbol: $(grep -m1 '\$_fix_' "$out"))"
}

# The inversion axiom of the family <family> in <part> states the index
# equation <equation>, and the bundle has no fresh fixpoint symbol.
require_inverse() {
  require_fragment "$1" "$2" "\$_inversion_$m.$2" "$3"
  forbid_fresh_fix "$1" "$2"
}

# The applied typing axiom of the constructor <constructor> in <part> has
# the result type <type>, and the bundle has no fresh fixpoint symbol.
require_introduction() {
  require_fragment "$1" "$2" "\$_typeof_$m.$2\$applied" "(\$HasType @ $3)))"
  forbid_fresh_fix "$1" "$2"
}

# The bundles of <declaration> in the parts <a> and <b> are equal up to
# fresh identifiers.
require_same_bundle() {
  local decl=$1 a=$2 b=$3 part
  for part in "$a" "$b"; do
    bundle "$part" "$decl"
    lines_by_skeleton "$out" > "$scratch/$part"
  done
  cmp -s "$scratch/$a" "$scratch/$b" ||
    fail "$decl (the bundles of $a and $b differ beyond fresh identifiers:" \
      "$(diff "$scratch/$a" "$scratch/$b" | head -n 4))"
}

add() { printf '((%s.add @ %s) @ %s)' "$N" "$1" "$2"; }
mul() { printf '((%s.mul @ %s) @ %s)' "$N" "$1" "$2"; }

# The inverse states the exposed index over the named functions, and the
# introduction the index as the declaration wrote it.
require_inverse on app2 "($i = $(add "$n" "$mm"))"
require_introduction on mk2 "(($m.mk2 @ $n1) @ $m2)) @ ($m.app2 @ $(add "$n1" "$m2"))"
require_inverse on app3 "($i = ($S @ $(add "$n" "$mm")))"
require_introduction on mk3 "(($m.mk3 @ $n1) @ $m2)) @ ($m.app3 @ $(add "($S @ $n1)" "$m2"))"
require_inverse on fam_2 "($i = ($S @ ($S @ $n)))"
require_introduction on mk2n "($m.mk2n @ $n1)) @ ($m.fam_2 @ $(add "($S @ ($S @ $O))" "$n1"))"
require_inverse on fam_s "($i = ($S @ $(mul "$n" "$mm")))"
require_introduction on mks "(($m.mks @ $n1) @ $m2)) @ ($m.fam_s @ ($S @ $(mul "$n1" "$m2")))"
require_inverse on joined "(var_1_\$Anonymous_#2 = $(add 'var_2_m_#5' 'var_1_n_#4'))"
require_fragment on join "\$_typeof_$m.join\$applied" \
  "(\$HasType @ (((($m.join @ var_0_A_#1) @ var_1_n_#2) @ var_2_m_#3) @ var_3_\$Anonymous_#4)) @ (($m.joined @ var_0_A_#1) @ $(add 'var_2_m_#3' 'var_1_n_#2'))"
forbid_fresh_fix on join
require_inverse on stepv \
  "((& @ (var_1_\$Anonymous_#2 = ($S @ $(add "$n" "$mm")))) @ (var_0_\$Anonymous_#1 = $(mul "$n" "$mm")))"
require_fragment on st "$m.st" \
  "(($m.stepv @ $(mul 0_n 1_m)) @ $(add "($S @ 0_n)" 1_m))"
forbid_fresh_fix on st
require_inverse on fam_d "($i = ($m.double @ $n))"
require_introduction on mkd "($m.mkd @ $n1)) @ ($m.fam_d @ ($m.double @ $n1))"
require_inverse on fam_l "($i = ($S @ (($D.length @ $D.nat) @ var_1_l_#4)))"
require_introduction on mkl \
  "(($m.mkl @ var_0_x_#1) @ var_1_l_#2)) @ ($m.fam_l @ (($D.length @ $D.nat) @ ((($D.cons @ $D.nat) @ var_0_x_#1) @ var_1_l_#2)))"

# An index that reduces to a field: the family stays forded, with the field
# as the index, and the enumeration typing of its constructor states the
# index as written.  The inverse solves the field by the index; with Hammer
# InversionSimplification unset it states the equation of the index with the
# field.
require_fragment on fam_id "\$_inversion_$m.fam_id" \
  "(=> @ ((& @ (X#2 = ($m.mkid @ $i))) @ \$True))"
require_fragment on fam_id "\$_inversion_$m.fam_id" \
  "((& @ ((\$HasType @ $i) @ $D.nat)) @ (X#2 = ($m.mkid @ $i)))"
require_fragment unsimplified fam_id "\$_inversion_$m.fam_id" \
  "((& @ ($i = $n)) @ (X#2 = ($m.mkid @ $n)))"
require_fragment on mkid "\$_typeof_$m.mkid\$applied" \
  "(($m.mkid @ $n1) = ($m.mkid @ (($D.id @ $D.nat) @ $n1)))"

# Through the other components of a block, named by their constants.
require_inverse on fam_m "($i = ($S @ ($m.f2 @ $n)))"
require_inverse on fam_t "($i = ($S @ ($m.fsize @ var_1_f_#4)))"
require_inverse on fam_c "($i = ($S @ ($S @ ($m.c2 @ $n))))"
require_inverse on fam_q "($i = ($S @ ($S @ (($m.qe @ var_0_c_#3) @ var_1_n_#4))))"
# With Hammer MutualFixpoints unset no component has a sibling, and each
# index is read as written.
require_inverse nomutual fam_m "($i = ($m.f1 @ ($S @ $n)))"
require_inverse nomutual fam_t "($i = ($m.tsize @ (($m.node @ var_0_k_#3) @ var_1_f_#4)))"
require_inverse nomutual fam_c "($i = ($m.c0 @ ($S @ ($S @ $n))))"
require_inverse nomutual fam_q "($i = (($m.qe @ var_0_c_#3) @ ($S @ ($S @ var_1_n_#4))))"

# The fallbacks: a block with no sibling constant, a hidden fixpoint, the
# exposure limit.  Each index is read as written.
require_inverse on fam_cm "($i = ($m.cman @ ($S @ ($S @ $n))))"
require_inverse on fam_h "($i = ($m.hid @ $n))"
two="($S @ ($S @ $O))"
nine="($S @ ($S @ ($S @ ($S @ ($S @ ($S @ ($S @ ($S @ ($S @ $O)))))))))"
require_inverse on fam_p "($i = (($N.pow @ $two) @ $nine))"
for part_decl in "on fam_p" "on mkp"; do
  # shellcheck disable=SC2086
  bundle $part_decl
  size=$(wc -c < "$out")
  [ "$size" -lt 4000 ] || fail "$current (the bundle has $size bytes)"
done

# A library family: the index (l ++ [y]) ++ [x] of Desc over the named app.
desc=Stdlib.Relations.Relation_Operators.Desc
app() { printf '(((%s.app @ var_0_A_#1) @ %s) @ %s)' "$D" "$1" "$2"; }
single() {
  printf '(((%s.cons @ var_0_A_#1) @ %s) @ (%s.nil @ var_0_A_#1))' "$D" "$1" "$D"
}
require_fragment on Desc "\$_inversion_$desc" \
  "(var_2_\$Anonymous_#3 = $(app "$(app 'var_4_l_#7' "$(single 'var_3_y_#6')")" "$(single 'var_2_x_#5')"))"
forbid_fresh_fix on Desc

# A type and a proof at an index position are not exposed: the type is the
# index as written, and the proof, which the translation erases, leaves no
# equation.  The field that the first index of fam_pr reduces to is solved;
# with Hammer InversionSimplification unset the index has its equation.
require_inverse on fam_ty "($i = (($D.id @ Type) @ var_0_A_#3))"
require_fragment on fam_pr "\$_inversion_$m.fam_pr" \
  "@ ((& @ ((\$HasType @ $n1) @ $D.nat)) @ (X#2 = ($m.mkpr @ $n1)))"
require_fragment unsimplified fam_pr "\$_inversion_$m.fam_pr" \
  "?[$n : \$Any]: (((& @ ((\$HasType @ $n) @ $D.nat))"\
" @ ((& @ ($n1 = $n)) @ (X#2 = ($m.mkpr @ $n))))"

# A constructor-valued index whose constructor's result holds 10^5
# successors: the reader takes the constructor's telescope as written, and
# the translation stays fast and small.  The index of fam_w holds the
# computation too; that of fam_w2 holds it only through wr.
require_inverse on fam_w "(var_1_\$Anonymous_#2 = ($m.wr @ var_0_x_#4))"
require_inverse on fam_w2 "($i = ($m.wr @ var_0_x_#3))"
for decl in fam_w mkw fam_w2 mkw2; do
  bundle on "$decl"
  secs=$(sed -nE 's/^Finished transaction in ([0-9.]+) secs.*/\1/p' "$out")
  [ -n "$secs" ] || fail "$current (no timing)"
  awk -v s="$secs" 'BEGIN { exit !(s < 5) }' ||
    fail "$current (translated in $secs s)"
  size=$(wc -c < "$out")
  [ "$size" -lt 4000 ] || fail "$current (the bundle has $size bytes)"
done

# A let is zeta-reduced and a cast dropped, where an unfolding produces them
# (fam_sl, fam_sc) and where the index writes them (fam_ci).
require_inverse on fam_sl "($i = ($S @ $(add "$n" "$n")))"
require_inverse on fam_sc "($i = ($S @ $(add "$n" "$n")))"
require_inverse on fam_ci "($i = ($S @ $(add "$n" "$O")))"
# A let whose zeta-reduction exceeds the node limit: the index is read as
# written, its lets lifted where the index writes them (fam_lw) and the
# unfolded definition kept where an unfolding produces them (fam_lu).
let_f="((\$_let_var_6_f_#4_#5 @ $i) @ $n)"
require_inverse on fam_lw "($i = $(add "$let_f" "$let_f"))"
require_inverse on fam_lu "($i = ($m.lets @ $n))"
# An abstraction that an unfolding produces: the index is read as written.
require_inverse on fam_f "($i = ($m.wrapf @ $n))"
# A match the index writes is kept under the exposed successor.
require_inverse on fam_am \
  "($i = ($S @ ((\$_case_$D.nat\$#4 @ $i) @ $n)))"
# A sum stuck on its first argument is read as written, where the
# evaluation reads the opaque call alone.
require_inverse on fam_o "($i = $(add "$O" "($m.opq @ $n)"))"
require_inverse off fam_o "($i = ($m.opq @ $n))"
# The evaluation drops the cast of fam_ci as well.
require_fragment off fam_ci "\$_inversion_$m.fam_ci" "($i = ($S @ (((\$_fix_"

# The exposure lifts nothing the index as written does not: in every
# bundle translated with Hammer IndexTerms set, an inversion axiom mentions
# a lifted symbol only where the index writes the form it lifts -- the
# match of fam_am and the lets of fam_lw.
lifted='\$_(let|cast|fix|case|lam|prop|type)_'
while read -r part decl; do
  case "$decl" in
    fam_am) allowed='$_case_' ;;
    fam_lw) allowed='$_let_' ;;
    *) allowed= ;;
  esac
  bundle "$part" "$decl"
  found=$(sed -n '/^\$_inversion_/p' "$out" | { grep -oE "$lifted" || true; } |
    sort -u | tr '\n' ' ')
  [ "$found" = "${allowed:+$allowed }" ] ||
    fail "$current (lifted symbols in an inverse: ${found:-none};" \
      "expected: ${allowed:-none})"
done < <(sed -nE 's/^index_terms: (on|nomutual|again) (.*)$/\1 \2/p' "$all")

# With Hammer IndexTerms unset the result type is evaluated: the recursive
# calls are fresh fixpoint symbols and the type index is reduced, to the
# field that the inverse solves.
for decl in app3 stepv fam_m Desc; do
  bundle off "$decl"
  grep -q "^\\\$_inversion_.*\\\$_fix_" "$out" ||
    fail "$current (expected a fresh fixpoint symbol in the inverse)"
done
require_fragment off fam_ty "\$_inversion_$m.fam_ty" \
  "((& @ ((\$HasType @ var_1_\$Anonymous_#3) @ $i))"\
" @ (X#2 = (($m.mkty @ $i) @ "
require_fragment unsimplified-off fam_ty "\$_inversion_$m.fam_ty" \
  "($i = var_0_A_#3)"

# Set again after it was unset, in one process: the bundles are those of
# the first part.
for decl in app3 stepv fam_ty fam_m; do
  require_same_bundle "$decl" on again
done

echo "index terms translation assertions passed"
