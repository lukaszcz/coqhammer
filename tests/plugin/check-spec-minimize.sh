#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the problems `rocq c spec_minimize.v` writes to the dump directory:
# selected.p, from the premises selected for the goal, and the minimized
# problems min-*.p of hammer_replay_min.
set -euo pipefail

dir=$1
assert_context="spec_minimize"
# shellcheck source=transl-assert-lib.sh
. "$(dirname "$0")/transl-assert-lib.sh"

# Point the library's $out at one written problem.
problem() {
  out=$dir/$1
  [ -s "$out" ] || fail "$1 (not written)"
}

require_axiom() {
  require_line "$1 axiom $2" "fof('$2', axiom, "
}

forbid_axiom() {
  forbid_line "$1 axiom $2" "fof('$2', axiom, "
}

# No axiom of the problem comes from the declaration of packet: no axiom
# name mentions the family or its constructor pack, whatever the kind of the
# axiom, except the $tdef_ link of the type symbol packet, which comes with
# every occurrence of the symbol, here in the typing of h.
forbid_family_bundle() {
  local label=$1
  local names
  mapfile -t names < <(grep -o "^fof('[^']*spec_defs\.pack[^']*'" "$out" |
                         cut -d"'" -f2 | grep -vFx '$tdef_spec_defs.packet' || true)
  [ "${#names[@]}" -eq 0 ] ||
    fail "$label (axioms of the declaration of packet: ${names[*]})"
}

# The positive control of the forbid_axiom checks below: the lemma is among
# the premises selected for the goal, so that only minimization can drop it.
problem selected.p
lines_with_prefix "fof('spec_minimize.unrelated', axiom, " | grep -q . ||
  fail "selected.p (spec_minimize.unrelated is not among the 64 premises selected for the goal: premise selection changed, not minimization; check the selection first, with predict 64 in the proof of minimized_packet, and replace the lemma by one that is selected)"
require_axiom selected.p '$_inversion_spec_defs.packet'

# The family is kept through its generic inverse, and through an inverse
# split by an ordinal just the same: the two problems are identical.
problem min-generic.p
require_axiom min-generic.p '$_inversion_spec_defs.packet'
require_axiom min-generic.p '$_typeof_h'
forbid_axiom min-generic.p spec_minimize.unrelated
problem min-ordinal.p
cmp -s "$dir/min-generic.p" "$dir/min-ordinal.p" ||
  fail "min-ordinal.p (differs from min-generic.p)"

# A local fact names the family as a hint only: the problem keeps h and none
# of the declaration of packet.
problem min-hinv.p
require_axiom min-hinv.p '$_typeof_h'
forbid_family_bundle min-hinv.p
forbid_axiom min-hinv.p spec_minimize.unrelated
