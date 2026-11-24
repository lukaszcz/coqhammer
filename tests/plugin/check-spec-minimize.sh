#!/usr/bin/env bash
# Checks the problems `rocq c spec_minimize.v` writes to the dump directory:
# selected.p, from the premises selected for the goal, and the minimized
# problems min-*.p of hammer_replay_min.
set -euo pipefail

dir=$1
assert_context="spec_minimize"
. "$(dirname "$0")/transl-assert-lib.sh"

# The names of the axioms of the declaration of packet: those its
# declaration emits about the family and its constructor pack, and its
# eliminators.  The $tdef_ link of the type symbol packet is not one of
# them: it comes with every occurrence of the symbol, here in the typing of h.
bundle_re='^fof\('\''(\$_[a-z_]+_|\$adef_)?spec_defs\.pack'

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

forbid_family_bundle() {
  local label=$1
  local names
  mapfile -t names < <(grep -E "$bundle_re" "$out" | cut -d"'" -f2 || true)
  [ "${#names[@]}" -eq 0 ] ||
    fail "$label (axioms of the declaration of packet: ${names[*]})"
}

problem selected.p
require_axiom selected.p spec_minimize.unrelated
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
