#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the problems `rocq c provenance.v` dumps to the directory given
# and their provenance sidecars: each sidecar binds itself to its problem's
# bytes by their SHA-256 and lists every formula of the problem once; that
# of provenance.p names the bundle of each formula of the goal's context,
# and that of provenance-bridge.p the bundle of the membership bridge of
# bool.
set -euo pipefail

dir=$1
assert_context="provenance"
# shellcheck source=transl-assert-lib.sh
. "$(dirname "$0")/transl-assert-lib.sh"

make_scratch_dir
tab=$'\t'
origin='(goal|hyp:[^,]+|global:[^,]+|background)'

# Points $problem and $out at the problem <name> and its sidecar, which binds
# itself to the problem's bytes, and has one line per formula of the
# problem, conjecture included, every line a name, a tab and a list of
# origins of the four kinds.
read_sidecar() {
  problem=$dir/$1
  out=$problem.prov
  [ -s "$problem" ] || fail "$1 (not written)"
  [ -s "$out" ] || fail "$1.prov (not written)"
  local expected_hash recorded_hash malformed
  expected_hash="# sha256 $(sha256sum "$problem" | cut -d' ' -f1)"
  recorded_hash=$(head -n 1 "$out")
  [ "$recorded_hash" = "$expected_hash" ] ||
    fail "$1: recorded hash ($recorded_hash; expected: $expected_hash)"
  grep -o "^fof('[^']*'" "$problem" | cut -d"'" -f2 | LC_ALL=C sort > "$scratch/formulas"
  tail -n +2 "$out" | cut -f1 > "$scratch/names"
  cmp -s "$scratch/formulas" "$scratch/names" ||
    fail "$1: the names of the sidecar are not those of the problem's formulas, in byte order: $(diff "$scratch/formulas" "$scratch/names" | head -n 5)"
  malformed=$(tail -n +2 "$out" | grep -Evc "^[^$tab]+$tab$origin(,$origin)*\$" || true)
  [ "$malformed" -eq 0 ] || fail "$1: $malformed malformed sidecar lines"
}

read_sidecar provenance.p

require_exact_line 'typing of the data hypothesis' "\$_typeof_h$tab" "\$_typeof_h${tab}hyp:h"
require_exact_line 'typing of the function hypothesis' "\$_typeof_g$tab" "\$_typeof_g${tab}hyp:g"
require_exact_line 'applied typing of the function hypothesis' "\$_typeof_g\$applied$tab" \
  "\$_typeof_g\$applied${tab}hyp:g"
require_exact_line 'the proof hypothesis' "p$tab" "p${tab}hyp:p"
require_exact_line 'the local definition' "\$_def_d$tab" "\$_def_d${tab}hyp:d"
require_exact_line 'the conjecture' "_HAMMER_GOAL$tab" "_HAMMER_GOAL${tab}goal"
require_exact_line 'the selected lemma' "provenance.packet_step$tab" \
  "provenance.packet_step${tab}global:provenance.packet_step"
require_exact_line 'a fixed background axiom' "_HAMMER_COQ_TRUE$tab" \
  "_HAMMER_COQ_TRUE${tab}background"

# The axioms the TPTP writer adds itself are in no bundle either, those
# about a symbol of a hypothesis included: here the definitions of the arity
# variants of the function f.
require_exact_line 'the arity variant of f at one argument' "\$adef_f_\$a1$tab" \
  "\$adef_f_\$a1${tab}background"
require_exact_line 'the arity variant of f at two arguments' "\$adef_f_\$a2$tab" \
  "\$adef_f_\$a2${tab}background"
written=$(grep -Ec "^\\\$[at]def_" "$out" || true)
[ "$written" -ge 1 ] || fail "no axiom added by the TPTP writer (\$adef_, \$tdef_) to check"
misattributed=$(grep -E "^\\\$[at]def_" "$out" | grep -Evc "$tab(background)\$" || true)
[ "$misattributed" -eq 0 ] ||
  fail "$misattributed axioms added by the TPTP writer are not exactly background"

# An axiom in several bundles lists them all: the unfolding axiom of the
# arrow type nat -> nat is in the bundle of g and in that of S.
shared=$(grep -Ec "^\\\$_arrow_[0-9]+$tab([^$tab]*,)?global:Corelib\\.Init\\.Datatypes\\.S,([^$tab]*,)?hyp:g(,|\$)" "$out" || true)
[ "$shared" -ge 1 ] ||
  fail "no arrow unfolding axiom lists both global:Corelib.Init.Datatypes.S and hyp:g"

# With Hammer MembershipBridge unset the problem has no membership bridge.
! grep -Eq "^\\\$_member_[0-9]+$tab" "$out" ||
  fail "a membership bridge (\$_member_) in provenance.p.prov"

# A membership bridge is in the bundle of each declaration whose type has
# the bridged type as a term: the bridge of bool, the $_member_ axiom of the
# problem whose left side is the membership in bool, is in that of l.  The
# selected premises may bring the bridges of other types.
read_sidecar provenance-bridge.p
bridges=$(grep -Ec "^\\\$_member_[0-9]+$tab" "$out" || true)
[ "$bridges" -ge 1 ] ||
  fail "no membership bridge (\$_member_) in the sidecar"
tptp_bool=cCorelib_2eInit_2eDatatypes_2ebool___24t
mapfile -t bool_bridges < <(
  grep -E "^fof\('\\\$_member_[0-9]+', axiom, !\[[A-Za-z0-9_]+\]:\($tptp_bool\(" "$problem" |
    cut -d"'" -f2
)
[ "${#bool_bridges[@]}" -eq 1 ] ||
  fail "expected one membership bridge of bool in provenance-bridge.p; found ${#bool_bridges[@]}"
bool_origins=$(awk -F"$tab" -v name="${bool_bridges[0]}" '$1 == name { print $2 }' "$out")
[[ ",$bool_origins," == *",hyp:l,"* ]] ||
  fail "the membership bridge of bool, ${bool_bridges[0]}, does not list hyp:l ($bool_origins)"
