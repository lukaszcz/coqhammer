#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the problems `rocq c spec_minimize.v` writes to the dump directory:
# selected.p and selected-nodup.p, from the premises selected for two goals,
# and the minimized problems min-*.p of hammer_replay_min.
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

# The problem has no axiom named <name>, nor <name>$<n>, a rule at a
# pattern.
forbid_axiom_or_rules() {
  local pattern count
  pattern="^fof\\('$(literal_pattern "$2")"'(\$[0-9]+)?'"', axiom, "
  count=$(grep -Ec "$pattern" "$out" || true)
  [ "$count" -eq 0 ] ||
    fail "$1 (axioms $2 or $2\$<n>: $count)"
}

# No axiom of the problem comes from the declaration of the family whose
# qualified name begins with <prefix>: no axiom name mentions it, whatever
# the kind of the axiom, except the local facts $_hinv_ of hypotheses and
# the $tdef_ and $adef_ links of the family's symbols and of its
# constructors', which come with every occurrence of a symbol.
forbid_family_bundle() {
  local label=$1
  local prefix=$2
  local names pattern
  pattern="^fof('[^']*$(literal_pattern "$prefix")[^']*'"
  mapfile -t names < <(grep -o "$pattern" "$out" | cut -d"'" -f2 |
                         grep -v '^\$\(tdef\|adef\|_hinv\)_' || true)
  [ "${#names[@]}" -eq 0 ] ||
    fail "$label (axioms of the declaration of $prefix: ${names[*]})"
}

# The positive control of the forbid_axiom checks below: the lemma is among
# the premises selected for the goal, so that only minimization can drop it.
problem selected.p
lines_with_prefix "fof('spec_minimize.unrelated', axiom, " | grep -q . ||
  fail "selected.p (spec_minimize.unrelated is not among the 64 premises selected for the goal: premise selection changed, not minimization; check the selection first, with predict 64 in the proof of minimized_packet, and replace the lemma by one that is selected)"
require_axiom selected.p '$_inversion_spec_defs.packet'

# The family is kept through its generic inverse.
problem min-generic.p
require_axiom min-generic.p '$_inversion_spec_defs.packet'
require_axiom min-generic.p '$_typeof_h'
forbid_axiom min-generic.p spec_minimize.unrelated

# A local fact names the family as a hint only: the problem keeps h's
# bundle, its typing and its fact, and none of the declaration of packet.
problem min-hinv.p
require_axiom min-hinv.p '$_typeof_h'
require_axiom min-hinv.p '$_hinv_h$spec_defs.packet'
forbid_family_bundle min-hinv.p spec_defs.pack
forbid_axiom min-hinv.p spec_minimize.unrelated

# A rule at a pattern keeps the bundle of its family, the generic inverse
# and the rules, just as the generic inverse does: the two problems are
# identical.
problem min-rule.p
require_axiom min-rule.p '$_inversion_spec_defs.ev'
require_axiom min-rule.p '$_inversion_spec_defs.ev$3'
require_axiom min-rule.p h
problem min-inverse.p
cmp -s "$dir/min-rule.p" "$dir/min-inverse.p" ||
  fail "min-rule.p (differs from min-inverse.p)"

# The premises selected for the goal over NoDup hold the local fact of h and
# the statements of the constructors of NoDup, but not the inductive NoDup:
# no inverse of it, no rule of it at a pattern and no typing of it.  The
# problem minimized to the fact holds no axiom of the declaration of NoDup
# either: the hint NoDup comes from the fact's name alone.
problem selected-nodup.p
require_axiom selected-nodup.p '$_hinv_h$Stdlib.Lists.List.NoDup'
require_axiom selected-nodup.p Stdlib.Lists.List.NoDup_nil
require_axiom selected-nodup.p Stdlib.Lists.List.NoDup_cons
forbid_axiom_or_rules selected-nodup.p '$_inversion_Stdlib.Lists.List.NoDup'
forbid_axiom selected-nodup.p '$_typeof_Stdlib.Lists.List.NoDup'
problem min-fact.p
require_axiom min-fact.p '$_hinv_h$Stdlib.Lists.List.NoDup'
require_axiom min-fact.p h
forbid_family_bundle min-fact.p Stdlib.Lists.List.NoDup
