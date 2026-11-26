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

# andb mentions bool as a term: by default its bundle has the bridge of bool,
# with the switches unset none.
bundle default andb
require_line "bridge of bool in $current" "$member"
for decl in list andb S; do
  bundle off "$decl"
  forbid_line "bridge in $current" "$member"
done

# The type of andb has erasable content: with the switches unset, its typing
# axiom is the conjunction of its two typing axioms of the default, and there
# is no applied typing axiom.  S has its membership alone.
read_bundles andb
require_joined_typing "$dt.andb" "$scratch/default" "$scratch/off"
read_bundles S
require_membership_typing "$dt.S" "$scratch/default" "$scratch/off"

echo "switches off translation assertions passed"
