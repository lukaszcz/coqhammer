#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks canon-rules.py on problems written here by hand, of a family m.fam
# with a generic inverse, a rule, the local fact of a hypothesis h at a
# lifted lambda and the bridge of a type m.b: two problems that differ only
# in the numbers the translation mints, one that holds the same records
# encoded as a problem whose other records make the writer write them
# otherwise, and one whose lambda differs; problems of a fact that differ
# only in the names it binds, and one whose variables are swapped; then
# what --resolve reports of the problem with a part of it left out, or
# repeated, and of a problem whose names hold a prime.
#
# Usage: test-canon-rules.sh
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
assert_context=canon-rules
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

make_scratch_dir

# The record fof('<name>', axiom, <formula>). of the formula given in pieces.
record() {
  local name=$1
  shift
  printf "fof('%s', axiom, %s).\n" "$name" "$(printf '%s' "$@")"
}

# The problem of the family with the lambda numbered <lam>, the bridge
# <member>, the subject <x> of the inverse and the binder number <a>, the
# body <body> of the lambda and the encoding <encoding>: "plain", or
# "other", where the types are written at no typing predicate, m.fam
# applied with its arity axiom, and m.P is a term elsewhere, so that its
# atoms are written p(...).
problem() {
  local lam=$1 member=$2 x=$3 a=$4 body=$5 encoding=$6
  local pred=cm_2eP___24a1\(cm_2eb\)
  # The typing of <subject> at the type <head> applied to <argument>.
  typed() {
    local head=$1 argument=$2 subject=$3
    if [ "$encoding" = plain ]; then
      printf '%s___24t(%s%s)' "$head" "${argument:+$argument,}" "$subject"
    elif [ -n "$argument" ]; then
      printf 't(%s, %s___24a1(%s))' "$subject" "$head" "$argument"
    else
      printf 't(%s, %s)' "$subject" "$head"
    fi
  }
  [ "$encoding" = plain ] || pred="p($pred)"
  record "\$_hinv_h\$m.fam" \
    "($(typed cm_2efam "c_24__lam__${lam}" ch) & " \
    "(p(c_24__lam__${lam}___24a1(ch)) & $pred))"
  record "\$_inversion_m.fam" \
    "![V${x},Vvar__0__a__${a}]:(" \
    "$(typed cm_2efam "Vvar__0__a__${a}" "V${x}")" \
    " => (V${x} = cm_2emk___24a1(Vvar__0__a__${a})))"
  record "\$_inversion_m.fam\$1" "![Vvar__var__${x}__${a}]:~ " \
    "($(typed cm_2efam cm_2ez "Vvar__var__${x}__${a}"))"
  record "\$_lam_${lam}" "![Vv__CANONICAL__0]:(" \
    "p(c_24__lam__${lam}___24a1(Vv__CANONICAL__0)) <=> " \
    "p(cm_2eq___24a1(cm_2e${body}(Vv__CANONICAL__0))))"
  record "\$_lam_${lam}\$term" "![Vv__CANONICAL__0]:(" \
    "c_24__lam__${lam}___24a1(Vv__CANONICAL__0) = " \
    "cm_2eq___24a1(cm_2e${body}(Vv__CANONICAL__0)))"
  record "\$_member_${member}" "![Vvar__${member}]:(" \
    "$(typed cm_2eb "" "Vvar__${member}") <=> " \
    "((Vvar__${member} = cm_2etrue) | (Vvar__${member} = cm_2efalse)))"
  if [ "$encoding" = other ]; then
    record other "p(cm_2eg___24a1(cm_2eP___24a1(cm_2ez)))"
    record "\$adef_m.fam_\$a1" "![V_24X1]:(happ(cm_2efam,V_24X1)" \
      " = cm_2efam___24a1(V_24X1))"
  fi
  record "\$adef_\$_lam_${lam}_\$a1" "![V_24X1]:(" \
    "p(happ(c_24__lam__${lam},V_24X1)) <=> " \
    "c_24__lam__${lam}___24a1(V_24X1))"
  record "\$adef_m.P_\$a1" "![V_24X1]:(p(happ(cm_2eP,V_24X1))" \
    " <=> cm_2eP___24a1(V_24X1))"
  record "\$adef_m.mk_\$a1" "![V_24X1]:(happ(cm_2emk,V_24X1)" \
    " = cm_2emk___24a1(V_24X1))"
}

canon() {
  canon_rules "$1" '$_inversion_m.fam' '$_hinv_' '$_member_'
}

problem 17 21 X5 6 s plain | sort > "$scratch/left.p"
problem 3 108 X40 41 s plain | sort > "$scratch/right.p"
problem 9 4 X2 77 s other | sort > "$scratch/other.p"
problem 17 21 X5 6 r plain | sort > "$scratch/changed.p"

canon "$scratch/left.p" > "$scratch/left"
[ "$(wc -l < "$scratch/left")" -eq 4 ] ||
  fail "left (expected four records; found $(wc -l < "$scratch/left"))"
grep -Fq ' ;; *$term: ' "$scratch/left" ||
  fail "left (the defining axioms of the lambda not appended)"
canon "$scratch/right.p" | diff -u "$scratch/left" - >&2 ||
  fail "right (differs from left in more than its numbers)"
canon "$scratch/other.p" | diff -u "$scratch/left" - >&2 ||
  fail "other (differs from left in more than its encoding)"
if canon "$scratch/changed.p" | cmp -s "$scratch/left" -; then
  fail "changed (prints as left, though its lambda differs)"
fi

# The problem of the local fact of h binding <binders>, the first a
# variable of the lambda 5 at <x> and the second at m.s applied to <y>,
# with the defining axiom of the lambda, which binds Vv__CANONICAL__0.
bound_problem() {
  record "\$_hinv_h\$m.fam" "![$1]:(p(c_24__lam__5___24a1($2)) => " \
    "p(c_24__lam__5___24a1(cm_2es___24a1($3))))"
  record "\$_lam_5" "![Vv__CANONICAL__0]:(" \
    "p(c_24__lam__5___24a1(Vv__CANONICAL__0)) <=> " \
    "p(cm_2eq___24a1(Vv__CANONICAL__0)))"
}

# The names a formula binds are its own: the fact binding the name its
# definition binds prints as the one binding another, and not as the one
# whose variables are swapped.
bound_problem Vv__CANONICAL__0,VZ Vv__CANONICAL__0 VZ > "$scratch/shared.p"
bound_problem VY,VZ VY VZ > "$scratch/apart.p"
bound_problem VY,VZ VZ VY > "$scratch/swapped.p"
canon "$scratch/shared.p" > "$scratch/shared"
grep -Fq ' ;; *: ' "$scratch/shared" ||
  fail "shared (the defining axiom of the lambda not appended)"
canon "$scratch/apart.p" | diff -u "$scratch/shared" - >&2 ||
  fail "apart (differs from shared in more than its bound names)"
if canon "$scratch/swapped.p" | cmp -s "$scratch/shared" -; then
  fail "swapped (prints as shared, though its variables are swapped)"
fi

# --resolve finds nothing lacking in the problems as written, and in each
# problem with a part left out or repeated what is lacking.
resolve() {
  canon_rules --resolve '$_inversion_' '$_hinv_' -- "$@"
}
resolve "$scratch/left.p" "$scratch/right.p" "$scratch/other.p" >&2 ||
  fail "resolve (the problems as written lack something)"

# The inverse of a family m.f' and the definition of the lift of a let
# binding x', each name a prime escapes as the writer writes it in the
# name of a record ("~q") and in a symbol ("_27").
primed_problem() {
  record "\$_inversion_m.f~q" "![VX]:(cm_2ef_27___24a1(VX) => " \
    "(VX = c_24__let__0__x_27__9))"
  record "\$_def_\$_let_0_x~q_9" "(c_24__let__0__x_27__9 = cm_2ez)"
  record "\$adef_m.f~q_\$a1" "![V_24X1]:(p(happ(cm_2ef_27,V_24X1))" \
    " <=> cm_2ef_27___24a1(V_24X1))"
}
primed_problem > "$scratch/primed.p"
resolve "$scratch/primed.p" >&2 ||
  fail "primed (the problem as written lacks something)"
canon_rules "$scratch/primed.p" "\$_inversion_m.f'" > "$scratch/primed"
grep -Fq "\$_inversion_m.f': ![V1]:" "$scratch/primed" ||
  fail "primed (the inverse of m.f' not printed)"
grep -Fq ' ;; $_def_*: ' "$scratch/primed" ||
  fail "primed (the definition of the lift not appended)"

# The report of --resolve on the problem <broken>, next to right.p, holds
# <expected>.
require_report() {
  local broken=$1 expected=$2
  if resolve "$broken" "$scratch/right.p" > "$scratch/lacking"; then
    fail "resolve (nothing lacking in $broken)"
  fi
  grep -Fq -- "$broken: $expected" "$scratch/lacking" ||
    fail "resolve ($(cat "$scratch/lacking"); expected: $expected)"
}

# The problem left.p without the records beginning with <prefix> lacks
# <expected>.
require_lacking() {
  grep -vF -- "fof('$1" "$scratch/left.p" > "$scratch/broken.p"
  require_report "$scratch/broken.p" "$2"
}
require_lacking '$_lam_17' '$_hinv_h$m.fam: no defining axiom of $_lam_17'
require_lacking '$_member_21' '$_hinv_h$m.fam: no bridge of cm_2eb'
require_lacking '$adef_m.mk_$a1' \
  '$_inversion_m.fam: no arity axiom of m.mk_$a1'
{ cat "$scratch/left.p"; grep -F "fof('\$_inversion_m.fam\$1'" \
    "$scratch/left.p"; } > "$scratch/broken.p"
require_report "$scratch/broken.p" \
  '$_inversion_m.fam$1: the name of two records'
{ cat "$scratch/left.p"
  record term "p(cm_2eg___24a1(cm_2eP___24a1(cm_2ez)))"; } \
  > "$scratch/broken.p"
require_report "$scratch/broken.p" \
  'term: the predicate cm_2eP___24a1 as a term'
grep -vF "fof('\$adef_" "$scratch/primed.p" > "$scratch/broken.p"
require_report "$scratch/broken.p" \
  "\$_inversion_m.f': no arity axiom of m.f'_\$a1"
