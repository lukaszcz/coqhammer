#!/usr/bin/env bash
# Checks the output of spec_template.v ($1).  The output is split at the
# lines "spec_template: <part>" the file prints, and the template of a family
# within a part at the line "spec_template <family>" the command prints.  A
# family prints its template, then the line "refreshed" and its template
# asked for a second time, then the inductives of the constructors, the
# scope and the number of weaker guards, the first of which matches $facts,
# and last the clause estimate of its generic inverse.
set -euo pipefail

all=$1
assert_context=spec_template
bundle_marker='spec_template: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

dt=Corelib.Init.Datatypes
n='[0-9]+'
anon='var_[0-9]_\$Anonymous_[0-9]+'
facts='^(inductive |dependent |scope: )'

# Stdin without the second copy of each template.
first_copies() {
  awk -v facts="$facts" '
    $0 == "refreshed" { second = 1; next }
    $0 ~ facts { second = 0 }
    !second'
}

# The part <part> of the output, in $scratch/<file>.
save_part() {
  select_section "$all" "$bundle_marker" "$1"
  cp "$out" "$scratch/$2"
}

save_part families families
save_part "index terms unset" index-unset
save_part "index terms set" index-set
save_part "guard omission unset" omission-unset
save_part "guard omission set" omission-set
save_part "translation alone" alone
save_part "translation after the template" after
save_part "hidden constructor" hidden
save_part "recursive occurrences" recursive
save_part "kept proofs translated" kept-translated
save_part "estimates of the translation" estimates

# Point $out at the template of <family> in the part in $scratch/<file>,
# with the facts and the scope and without the second copy.
template() {
  current=$2
  select_section "$scratch/$1" "spec_template " "$2"
  first_copies < "$out" > "$scratch/template"
  out=$scratch/template
}

# Each family printed gives its template a second time, the same up to
# fresh binder names: a name of the second copy, var_<name>_N, put back to
# the <name> of the first it renames, gives the first copy, and no binder
# name of the first copy (a parameter, a formal, the subject, a field)
# occurs in the second.
mkdir "$scratch/printed"
awk -v dir="$scratch/printed" '
  index($0, "spec_template: ") == 1 { file = ""; next }
  index($0, "spec_template ") == 1 { file = dir "/" (++k) }
  file != "" { print > file }' "$all"
for printed in "$scratch"/printed/*; do
  current=$(head -n 1 "$printed")
  grep -Fxq refreshed "$printed" || fail "$current (no refreshed copy)"
  [[ $(tail -n 1 "$printed") == "estimate: "* ]] ||
    fail "$current (the estimate is not the last line)"
  awk 'NR > 1 && $0 == "refreshed" { exit } NR > 1' "$printed" \
    > "$scratch/first"
  awk -v facts="$facts" '
    $0 == "refreshed" { second = 1; next }
    $0 ~ facts { second = 0 }
    second' "$printed" > "$scratch/second"
  awk '
    NR == FNR {
      rest = $0
      while (match(rest, /[A-Za-z0-9_$.\047]+/)) {
        names[substr(rest, RSTART, RLENGTH)] = 1
        rest = substr(rest, RSTART + RLENGTH)
      }
      next
    }
    {
      rest = $0; res = ""
      while (match(rest, /[A-Za-z0-9_$.\047]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        res = res substr(rest, 1, RSTART - 1)
        rest = substr(rest, RSTART + RLENGTH)
        name = tok
        if (sub(/^var_/, "", name) && sub(/_[0-9]+$/, "", name) &&
            name in names)
          tok = name
        res = res tok
      }
      print res rest
    }' "$scratch/first" "$scratch/second" > "$scratch/put-back"
  diff -u "$scratch/first" "$scratch/put-back" >&2 ||
    fail "$current (the refreshed copy differs from the first)"
  while read -r binder; do
    if grep -Fwq -- "$binder" "$scratch/second"; then
      fail "$current (the refreshed copy binds $binder of the first)"
    fi
  done < <(sed -nE 's/^(param|formal|subject|Field) ([^ ]+).*/\2/p' \
             "$scratch/first")
done

# The templates and the verdicts of the families, up to fresh identifiers,
# are spec_template.expected.
expected=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/spec_template.expected
cat "$scratch/families" "$scratch/hidden" "$scratch/recursive" | first_copies |
  canonical_ids file > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "templates (differ from $expected up to fresh identifiers)"

# The scope of the optional rules.
for family in spec_defs.ev spec_defs.fin spec_defs.vec; do
  template families "$family"
  require_exact_line "scope of $current" "scope: " "scope: yes"
done
template families "$dt.bool"
require_exact_line "scope of $current" "scope: " "scope: no (enum)"
template families spec_template.emptyt
require_exact_line "scope of $current" "scope: " "scope: no (empty)"
forbid_line "branch of $current" "constructor "
template families spec_template.possub
require_exact_line "template of $current" "no template: " \
  "no template: declaration-level subset"
require_exact_line "scope of $current" "scope: " "scope: no (subset)"
template families Corelib.Init.Logic.eq
require_exact_line "branch of $current" "constructor " \
  "constructor Corelib.Init.Logic.eq_refl"
require_exact_line "scope of $current" "scope: " "scope: no (no inversion)"
template hidden spec_template.sbox
require_exact_line "template of $current" "no template: " \
  "no template: missing constructor spec_template.hiddenc"

# The fields whose type is a function applied to a field that the inverse
# solves, and whose guard holds a typing atom at a type that mentions it: of
# cfam, the fields of cft and cfu, at the fixpoint ct and the definition cu;
# not that of cfp, whose guard the translation computed away, nor those at a
# closed term, at a family or at a field the inverse does not solve.  Of
# cf2, the field at csg, whose guard is expanded around the typing atom at
# ct.  Families whose fields are not of such types have none.
template families spec_template.cfam
require_exact_line "weaker guards of $current" "weaker guards: " \
  "weaker guards: 2"
template families spec_template.cf2
require_exact_line "weaker guards of $current" "weaker guards: " \
  "weaker guards: 1"
for family in spec_defs.ev spec_defs.fin spec_defs.vec spec_defs.packet \
              spec_template.J spec_template.stepv; do
  template families "$family"
  require_exact_line "weaker guards of $current" "weaker guards: " \
    "weaker guards: 0"
done

# The clause estimate of the generic inverse is that of the inverse the
# translation states, and every axiom of these translations has one: a
# [Prop]-sorted family with no parameter and no index states nothing of its
# constructor, so its inverse is no clause.  A family that the translation
# states no inverse of, with no constructor, eq, or a subset at the
# declaration or a constructor hidden from the search, has no estimate.
for family in spec_defs.ev spec_defs.fin spec_defs.vec spec_template.cfam \
              spec_template.npf; do
  template families "$family"
  estimate=$(tail -n 1 "$out")
  out=$scratch/estimates
  current="translation of $family"
  require_exact_line "estimate of the inverse in $current" \
    "\$_inversion_$family: " "\$_inversion_$family: ${estimate#estimate: }"
done
out=$scratch/estimates
current="estimates of the translation"
require_exact_line "estimate of ev" '$_inversion_spec_defs.ev: ' \
  '$_inversion_spec_defs.ev: clauses=3 literals=9'
require_exact_line "estimate of npf" '$_inversion_spec_template.npf: ' \
  '$_inversion_spec_template.npf: clauses=1 literals=2'
forbid_line "inverse of emptyt" '$_inversion_spec_template.emptyt: '
if grep -Ev ': clauses=[0-9]+ literals=[0-9]+$' "$out" | grep -q .; then
  fail "$current (an axiom with no estimate)"
fi
for part_family in families:spec_template.emptyt \
                   families:Corelib.Init.Logic.eq \
                   families:spec_template.possub hidden:spec_template.sbox; do
  template "${part_family%%:*}" "${part_family#*:}"
  require_exact_line "estimate of $current" "estimate: " \
    "estimate: no inverse"
done

# The inductive of a constructor and whether it has a dependent field, read
# from the kernel.
for verdict in "dependent spec_defs.ev0: no" "dependent spec_defs.evSS: yes" \
               "dependent spec_defs.F1: no" "dependent spec_defs.FS: yes" \
               "dependent spec_defs.vnil: no" \
               "dependent spec_defs.vcons: yes" "dependent spec_defs.dp: yes" \
               "dependent Corelib.Init.Specif.existT: yes" \
               "dependent spec_template.pin: no" \
               "dependent spec_template.onst: yes" \
               "dependent spec_template.dfc: yes" \
               "inductive spec_template.nd: spec_template.tr" \
               "inductive spec_template.fc: spec_template.fo" \
               "inductive Corelib.Init.Logic.eq_refl: Corelib.Init.Logic.eq"; do
  grep -Fxq -- "$verdict" "$scratch/families" ||
    fail "kernel facts (expected: $verdict)"
done

# The retained arguments of a recursive occurrence are attributed where
# every proof argument is kept, and not where one is kept beside one
# dropped; the families are translated.
template families spec_template.pkq
require_line_matching "every proof kept in $current" "recursive " \
  "^recursive spec_template\\.pkq - same \\[PVar var_0_n_$n\\]$"
template families spec_template.pkd
require_line_matching "every proof kept in $current" "recursive " \
  "^recursive spec_template\\.pkd $anon same \\[PVar var_0_n_$n\\]$"
template families spec_template.pkm
require_exact_line "a proof kept and one dropped in $current" "recursive " \
  "recursive spec_template.pkm - other ?"
out=$scratch/kept-translated
for family in pkq pkd pkm; do
  current="translation of $family"
  require_line "inverse in $current" "\$_inversion_spec_template.$family: "
done

# A name that is not an inductive is reported, and nothing else is.
out=$all
require_exact_line "report of the diagnostic" "Hammer error: " \
  "Hammer error: Not an inductive type: $dt.nat_rect"
forbid_line "report of the diagnostic" "CoqHammer bug"

# A recursive entry exists exactly where a field's type names a family of
# the block.  It is known where the field's guard is a typing atom of the
# family: of a member of the block, a coinductive one included, and of a
# family of the block whose constructor is hidden.  Nothing is known of one
# in a list of the block or in an expanded guard, and a family of another
# block has none.
template families spec_template.fo
require_line_matching "member of the block in $current" "recursive " \
  "^recursive spec_template\\.tr $anon same \\[\\]$"
template families spec_template.cs
succ="PCtor\\($dt\\.S; ; PVar var_0_n_$n\\)"
require_line_matching "coinductive member in $current" "recursive " \
  "^recursive spec_template\\.cs $anon same \\[$succ\\]$"
template hidden spec_template.m1
require_line_matching "atom of the block in $current" "recursive " \
  "^recursive spec_template\\.m2 $anon same \\[PVar var_0_n_$n\\]$"
for check in tr:tr m1:m2 e1:e2; do
  template families "spec_template.${check%%:*}"
  require_line_matching "unknown occurrence in $current" "recursive " \
    "^recursive spec_template\\.${check#*:} $anon other \\?$"
done
for part in families hidden; do
  template "$part" spec_template.usehb
  forbid_line "recursive entry in $current" "recursive "
done
# An occurrence that is not attributed is not at the same parameters, and
# nothing is known of it: of a family of the block hidden from the search,
# and of one typed by a let, at a field and at a payload.
template hidden spec_template.hsib1
require_line_matching "hidden member of the block in $current" "recursive " \
  "^recursive spec_template\\.hsib2 $anon other \\?$"
template recursive spec_template.lt2
require_line_matching "field typed by a let in $current" "recursive " \
  "^recursive spec_template\\.lt2 $anon other \\?$"
template recursive spec_template.evl
require_exact_line "payload typed by a let in $current" "recursive " \
  "recursive spec_template.evl - other ?"
# An occurrence at the parameters of its own instance is at the same
# parameters, of the family and of the other family of a block, and one at
# a non-uniform parameter is not.
template families spec_template.pvec
require_line_matching "same parameters in $current" "recursive " \
  "^recursive spec_template\\.pvec $anon same \\[PVar var_1_n_$n\\]$"
template recursive spec_template.nu
require_line_matching "other parameters in $current" "recursive " \
  "^recursive spec_template\\.nu $anon other \\[PVar var_2_m_$n\\]$"
template recursive spec_template.tre
require_line_matching "the other family of the block in $current" \
  "recursive " "^recursive spec_template\\.fore $anon same \\[\\]$"
template recursive spec_template.fore
mapfile -t entries < <(lines_with_prefix "recursive ")
[[ ${#entries[@]} -eq 2 && ${entries[0]} == "recursive spec_template.tre "* &&
   ${entries[0]} == *" same []" && ${entries[1]} == *" same []" ]] ||
  fail "entries of $current (${entries[*]})"
# The index formal under a lifted symbol: in the stuck index of fnd, and in
# the guard of the field of bc typed by a product.
template recursive spec_template.fni
formal=$(sed -n 's/^formal //p' "$out")
read_unique_line "formal in a stuck index in $current" "index PStuck"
require_text "lift in a stuck index in $current" "$unique_line" \
  "index PStuck(((\$_lam_"
require_text "formal in a stuck index in $current" "$unique_line" \
  " @ $formal) @ var_0_f_"
template recursive spec_template.bnd
formal=$(sed -n 's/^formal //p' "$out")
guard=$(grep -F '(($_type_' "$out") || fail "no lifted product in $current"
require_text "lifted product in a field guard in $current" "$guard" \
  "Field var_1_"
require_text "formal in a field guard in $current" "$guard" \
  " @ $formal) @ var_0_n_"
# The equation of e1a is lifted once.
template families spec_template.e1
lifts=$(grep -Eo '\$_prop_[0-9]+' "$out" | sort -u | wc -l)
[ "$lifts" -eq 1 ] || fail "lifts of the equation in $current ($lifts)"

# Each template follows the settings at the time it is printed, and setting
# a switch back prints the template of the default.
template index-unset spec_template.stepv
mapfile -t indices < <(lines_with_prefix "index ")
[ "${#indices[@]}" -eq 2 ] || fail "indices of $current (${#indices[@]})"
for index in "${indices[@]}"; do
  [[ $index == *'$_fix_'* && $index != *Corelib.Init.Nat.* ]] ||
    fail "normal form with Hammer IndexTerms unset in $current ($index)"
done
template omission-unset spec_defs.fin
require_line_matching "guarded formal with omission unset in $current" \
  "formal " "^formal ($anon) : \\(\\(\\\$HasType @ \\1\\) @ $dt\\.nat\\)$"
for part_family in index-set:spec_template.stepv omission-set:spec_defs.fin; do
  template "${part_family%%:*}" "${part_family#*:}"
  canonical_ids file < "$out" > "$scratch/set"
  template families "${part_family#*:}"
  canonical_ids file < "$out" > "$scratch/default"
  diff -u "$scratch/default" "$scratch/set" >&2 ||
    fail "$current in ${part_family%%:*} (differs from the default)"
done

# The patterns of the indices.
template families spec_defs.ev
require_line_matching "nested successor in $current" "index PCtor($dt.S" \
  "^index PCtor\\($dt\\.S; ; PCtor\\($dt\\.S; ; PVar var_0_n_[0-9]+\\)\\)$"
template families spec_template.onlist
require_line_matching "cons with a parameter in $current" "index " \
  "^index PCtor\\($dt\\.cons; var_0_A_$n; PVar var_1_x_$n, PVar var_2_l_$n\\)$"
template families spec_template.onpbox
box='spec_template\.mkpbox'
require_line_matching "proof field dropped in $current" "index " \
  "^index PCtor\\($box; ; PVar var_0_n_$n, PVar var_2_m_$n\\)$"
template families spec_template.onsig
require_line_matching "erased subset constructor in $current" "index " \
  "^index PStuck\\(var_0_x_[0-9]+\\)$"
template families spec_template.onfun
require_exact_line "unsaturated constructor in $current" "index " \
  "index PStuck($dt.S)"
template families spec_template.stepv
mapfile -t indices < <(lines_with_prefix "index ")
[ "${#indices[@]}" -eq 2 ] || fail "indices of $current (${#indices[@]})"
[[ ${indices[0]} == "index PStuck(((Corelib.Init.Nat.mul @ "* ]] ||
  fail "stuck product in $current (${indices[0]})"
add="index PCtor($dt.S; ; PStuck(((Corelib.Init.Nat.add @ "
[[ ${indices[1]} == "$add"* ]] ||
  fail "stuck sum under a successor in $current (${indices[1]})"

# Printing a template leaves a later translation as it would have been, up
# to fresh identifiers.
for part in alone after; do
  out=$scratch/$part
  current=$part
  get_unique_line "inverse in $current" '$_inversion_spec_template.lfam: ' \
    > /dev/null
  lines_by_skeleton "$scratch/$part" > "$scratch/$part-canonical"
done
grep -q '\$_lam_' "$scratch/after" || fail "no lift in the translation"
diff -u "$scratch/alone-canonical" "$scratch/after-canonical" >&2 ||
  fail "translation after the template (differs from the translation alone)"

echo "spec template assertions passed"
