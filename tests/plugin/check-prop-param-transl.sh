#!/usr/bin/env bash
# Checks the problems prop_param_transl.v dumps into the directory $1.
set -euo pipefail

dumps=$1
assert_context=prop_param_transl
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

m=cprop__param__transl_2e
nat=cCorelib_2eInit_2eDatatypes_2enat
zero=cCorelib_2eInit_2eDatatypes_2eO
lifted_prop='c_24__prop__[0-9]+'

# Point $out at the dump <name>.
dump() {
  out=$dumps/$1
  [ -f "$out" ] || fail "missing dump $out"
}

# A closed proof in the slot typed by the parameter is erased: vcons, and
# cons of a library container, lose the argument.
dump pp-closed.p
require_line_matching "closed proof in vec" "fof('H', axiom, " \
  "^fof\('H', axiom, \(cw = ${m}vcons___24a3\($lifted_prop,$zero,${m}vnil___24a1\($lifted_prop\)\)\)\)\.$"
dump pp-list.p
require_line_matching "closed proof in list" "fof('H', axiom, " \
  "^fof\('H', axiom, \(cl = cCorelib_2eInit_2eDatatypes_2econs___24a2\($lifted_prop,cCorelib_2eInit_2eDatatypes_2enil___24a1\($lifted_prop\)\)\)\)\.$"

# A proof named by a hypothesis is kept, as is the payload at a data
# instance.
dump pp-hyp.p
require_exact_line "hypothesis proof in vec" "fof('_HAMMER_GOAL', conjecture, " \
  "fof('_HAMMER_GOAL', conjecture, (${m}vcons___24a4(cP,cn,cp,cw) = ${m}vcons___24a4(cP,cn,cp,cw)))."
dump pp-data.p
require_exact_line "data payload in vec" "fof('H', axiom, " \
  "fof('H', axiom, (cw = ${m}vcons___24a4($nat,$zero,ca,${m}vnil___24a1($nat))))."

# The inverse of vec with the switch on is the one with the switch off,
# dumped in the same process, without the guards of its parameter and its
# index: the consequent is the same.
vec_prefix="fof('\$_inversion_prop_param_transl.vec', axiom, "
dump pp-closed.p
read_unique_line "vec inverse with the switch on" "$vec_prefix"
on_inverse=$unique_line
dump pp-closed-guarded.p
read_unique_line "vec inverse with the switch off" "$vec_prefix"
off_inverse=$unique_line
read_tptp_binders "vec inverse with the switch on" "$on_inverse"
param=${tptp_binders[0]}
index=${tptp_binders[1]}
forbid_text "vec inverse with the switch on has no guard on its parameter" "$on_inverse" \
  "cType___24t($param)"
forbid_text "vec inverse with the switch on has no guard on its index" "$on_inverse" \
  "${nat}___24t($index) =>"
require_guards_inserted \
  "vec inverse with the switch off is the one with the switch on with the guards of $param and $index" \
  "$on_inverse" "$off_inverse" "cType___24t($param)" "${nat}___24t($index)"

echo "proof parameter translation assertions passed"
