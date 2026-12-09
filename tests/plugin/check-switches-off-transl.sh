#!/usr/bin/env bash
# Checks the output of switches_off_transl.v ($1).  The output is split at the
# lines "switches_off: <part> <declaration>" the file prints.
set -euo pipefail

all=$1
assert_context=switches_off_transl
bundle_marker='switches_off: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

dt=Corelib.Init.Datatypes
member='$_member_'

# The bundles of <declaration> by default and with the switches unset, in
# $scratch/default and $scratch/off.
read_bundles() {
  bundle default "$1"
  cp "$out" "$scratch/default"
  bundle off "$1"
  cp "$out" "$scratch/off"
}

# The inverse of list has the typing guard of its parameter, the first of its
# two outer binders, with the switches unset, and not by default.
inverse="\$_inversion_$dt.list: "
for part in default off; do
  bundle "$part" list
  read_unique_line "inverse of list in $current" "$inverse"
  parse_binders "inverse of list in $current" "${unique_line%%: (((=>*}" universal 2 list_binders
  guard="((=> @ ((\$HasType @ ${list_binders[0]}) @ Type))"
  if [ "$part" = default ]; then
    forbid_text "inverse of list in $current" "$unique_line" "$guard"
  else
    require_text "inverse of list in $current" "$unique_line" "$guard"
  fi
done

# andb mentions bool as a term, and its bundle has no bridge of bool: Hammer
# MembershipBridge is unset by default.  No bundle has a bridge.
for part in default off; do
  for decl in list andb S; do
    bundle "$part" "$decl"
    forbid_line "bridge in $current" "$member"
  done
done

# The type of andb has erasable content: with the switches unset, its typing
# axiom is the conjunction of its two typing axioms of the default, and there
# is no applied typing axiom.  S has its membership alone.
read_bundles andb
require_joined_typing "$dt.andb" "$scratch/default" "$scratch/off"
read_bundles S
require_membership_typing "$dt.S" "$scratch/default" "$scratch/off"

# The part "pinned", from its first line to the end of the output, is
# switches_off_transl.expected byte for byte, fresh identifiers included: the
# translation of the declarations of that part with the six switches unset,
# which does not change.  The numbering is compared as it is, so that a
# computation made whatever the switches, such as the key of a guard lookup,
# that consumed a fresh identifier would show here.
expected=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/switches_off_transl.expected
awk -v marker="${bundle_marker}pinned " 'index($0, marker) == 1 { inside = 1 } inside' \
  "$all" > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "part pinned (differs from $expected byte for byte)"

echo "switches off translation assertions passed"
