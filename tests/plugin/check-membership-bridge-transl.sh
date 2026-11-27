#!/usr/bin/env bash
# Checks the output of membership_bridge_transl.v ($1) and the problems it
# dumps into the directory $2.  The output is split at the lines
# "membership_bridge: <part> <declaration>" the file prints.
set -euo pipefail

all=$1
dumps=$2
assert_context=membership_bridge_transl
bundle_marker='membership_bridge: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=membership_bridge_transl
dt=Corelib.Init.Datatypes
bool=$dt.bool
member='$_member_'
declarations=(q_bool q_zero q_empty q_flag flag bools0 bools1 guard_only
              q_wrap_nat q_wrap_prop wrapT q_wrap_true q_sig_type q_family
              q_pred q_below q_self q_sumbool q_let q_fp q_proof_case q_cast)

# The bundle in $out holds exactly one bridge; its line is left in $bridge,
# its name in $bridge_name and its text up to fresh identifiers in
# $bridge_text.
require_one_bridge() {
  read_unique_line "bridge in $current" "$member"
  bridge=$unique_line
  bridge_name=${bridge%%: *}
  bridge_text=$(printf '%s\n' "$bridge" | canonical_ids line)
}

# The bridge of the type <type>, whose expansion at the variable var_#2 is
# <guard>, with no other binder than that variable.
closed_bridge() {
  printf '$_member_#1: ![var_#2 : $Any]: (((<=> @ (($HasType @ var_#2) @ %s)) @ %s))\n' "$1" "$2"
}

bool_guard='((| @ ((& @ (var_#2 = '$dt'.true)) @ $True)) @ ((& @ (var_#2 = '$dt'.false)) @ $True))'

require_bridge() {
  local expected=$1
  require_one_bridge
  [ "$bridge_text" = "$expected" ] ||
    fail "bridge in $current ($bridge; expected up to fresh identifiers: $expected)"
}

bundle default q_bool
require_bridge "$(closed_bridge "$bool" "$bool_guard")"
bool_bridge=$bridge_name

bundle default q_zero
require_bridge "$(closed_bridge \
  "((Corelib.Init.Specif.sig @ $dt.nat) @ \$_lam_#3)" \
  '((& @ (($HasType @ var_#2) @ '$dt'.nat)) @ (var_#2 = '$dt'.O))')"
lam=$(printf '%s\n' "$bridge" | grep -Eo '\$_lam_[0-9]+')
require_line "q_zero states the subset with the predicate of its bridge" \
  "$m.q_zero: (($m.Q @ ((Corelib.Init.Specif.sig @ $dt.nat) @ $lam)) @ "

bundle default q_empty
require_bridge "$(closed_bridge "$dt.Empty_set" '$False')"

# A type definition gets no bridge, and its unfolding axiom is the
# equivalence of its membership and the guard at its body.
for decl in q_flag flag; do
  bundle default "$decl"
  forbid_line "bridge in $current" "$member"
done
read_unique_line "unfolding axiom of flag" "\$_def_$m.flag: "
flag_def="\$_def_$m.flag: ![var_#1 : \$Any]: (((<=> @ ((\$HasType @ var_#1) @ $m.flag)) @ ${bool_guard//var_#2/var_#1}))"
[ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$flag_def" ] ||
  fail "unfolding axiom of flag ($unique_line; expected up to fresh identifiers: $flag_def)"

# One bool bridge for both declarations of list bool.
for decl in bools0 bools1; do
  bundle default "$decl"
  require_bridge "$(closed_bridge "$bool" "$bool_guard")"
  [ "$bridge_name" = "$bool_bridge" ] ||
    fail "bridge in $current ($bridge_name; expected the bridge of q_bool: $bool_bridge)"
done

# No bridge for a type that occurs only in guard position, for an instance
# at which its family is regular, or for an instance over a variable that is
# a proposition, a type, a type family or a predicate.
for decl in guard_only q_wrap_nat q_wrap_prop q_sig_type q_family q_pred; do
  bundle default "$decl"
  forbid_line "bridge in $current" "$member"
done

# The proof wrapT states the formula wrap True, a proposition by template
# polymorphism, which gets no bridge; as a term, in q_wrap_true, wrap True is
# an enumeration, and has its bridge.
bundle default wrapT
forbid_line "bridge in $current" "$member"
bundle default q_wrap_true
require_bridge "$(closed_bridge "($m.wrap @ \$True)" "((& @ (var_#2 = ($m.Wrap @ \$True))) @ \$True)")"

# No bridge for a type whose bridge lifts a subterm to a symbol of its own
# at each conversion: the sumbool of two compound propositions, a subset type
# whose predicate holds a let, one whose predicate holds a proposition in term
# position, which the expansion of the guard lifts, and an enumeration whose
# parameter holds a match on a proof or a cast.
for decl in q_sumbool q_let q_fp q_proof_case q_cast; do
  bundle default "$decl"
  forbid_line "bridge in $current" "$member"
done

# Every lifted symbol a default bundle defines is mentioned by an axiom other
# than its definitions, its links and the bridges: no bridge is left whose
# type holds a symbol of its own, and no definition of a symbol it alone
# mentioned.
for decl in "${declarations[@]}"; do
  bundle default "$decl"
  require_lifts_used "lifts in $current"
done

# The bridge of an instance over a term variable is closed over it.
below_type='((Corelib.Init.Specif.sig @ '$dt'.nat) @ ($_lam_#3 @ v_CANONICAL_0))'
below_guard='((& @ (($HasType @ var_#2) @ '$dt'.nat)) @ ((Corelib.Init.Peano.lt @ var_#2) @ v_CANONICAL_0))'
bundle default q_below
require_bridge '$_member_#1: ![v_CANONICAL_0 : $Any]: (![var_#2 : $Any]: (((<=> @ (($HasType @ var_#2) @ '"$below_type"')) @ '"$below_guard"')))'

# The subset type of q_self has its bridge, and the lifted match of its
# predicate guards the variable it closes over by the typing atom, with the
# bridge on and off.
self_atom="((\$HasType @ v_CANONICAL_0) @ ((Corelib.Init.Specif.sig @ $bool) @ "
require_self_atom() {
  local count
  count=$(lines_with_prefix '$_case_' | grep -cF -- "$self_atom" || true)
  [ "$count" -ge 1 ] ||
    fail "lifted match in $current (expected the typing atom: $self_atom)"
}
bundle default q_self
count=$(lines_with_prefix "$member" | grep -cF -- ") @ ((Corelib.Init.Specif.sig @ $bool) @ " || true)
[ "$count" -eq 1 ] ||
  fail "bridge of the subset type in $current (expected one; found $count)"
require_self_atom
bundle off q_self
require_self_atom

# After Hammer_cleanup, bools0 makes the bridge again, and the dumped bundle
# of bools1 carries that very bridge.
bundle hit bools0
require_bridge "$(closed_bridge "$bool" "$bool_guard")"
out=$dumps/bridge-hit.p
read_unique_line "bridge in bridge-hit.p" "fof('$member"
[[ $unique_line == "fof('$bridge_name', axiom, "* ]] ||
  fail "bridge in bridge-hit.p ($unique_line; expected the bridge of bools0: $bridge_name)"

# With the switch off, every bundle is the default one without its bridge.
for decl in "${declarations[@]}"; do
  bundle off "$decl"
  forbid_line "bridge in $current" "$member"
  off_text=$(canonical_ids file < "$out")
  bundle default "$decl"
  default_text=$(grep -Fv -- "$member" "$out" | canonical_ids file || true)
  [ "$off_text" = "$default_text" ] ||
    fail "$decl off (differs from the default bundle without its bridge)"
done

# Under ClosureGuards the bridge of bool is the same, the instances over a
# type variable get none, and the bridge closed over a term variable guards
# it.
bundle closure q_bool
require_bridge "$(closed_bridge "$bool" "$bool_guard")"
for decl in q_wrap_prop q_sig_type; do
  bundle closure "$decl"
  forbid_line "bridge in $current" "$member"
done
bundle closure q_below
require_bridge '$_member_#1: ![v_CANONICAL_0 : $Any]: (((=> @ (($HasType @ v_CANONICAL_0) @ '$dt'.nat)) @ ![var_#2 : $Any]: (((<=> @ (($HasType @ var_#2) @ '"$below_type"')) @ '"$below_guard"'))))'

# A problem with both declarations holds the bool bridge once.
out=$dumps/bridge-both.p
require_line "bools0 in bridge-both.p" "fof('\$_def_$m.bools0', axiom, "
require_line "bools1 in bridge-both.p" "fof('\$_def_$m.bools1', axiom, "
tptp_bool=cCorelib_2eInit_2eDatatypes_2ebool___24t
read_unique_line "bridge in bridge-both.p" "fof('$member"
[[ $unique_line == *"($tptp_bool("* ]] ||
  fail "bridge in bridge-both.p ($unique_line; expected the bridge of bool)"

# The dumped bridge of bool after its name and role, up to fresh
# identifiers: the same by default and under ClosureGuards.
tptp_bridge="![Vvar__#1]:($tptp_bool(Vvar__#1) <=> (((Vvar__#1 = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((Vvar__#1 = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))."

# On, off and on again: the problem with the bridge on is the same each time,
# it holds one bridge of bool, which is $tptp_bridge, and the problem with the
# bridge off holds no bridge.
check_on_off_on() {
  local prefix=$1
  local on1=$dumps/$prefix-on1.p
  local on2=$dumps/$prefix-on2.p
  local off=$dumps/$prefix-off.p
  local -a lines
  cmp -s "$on1" "$on2" ||
    fail "$prefix-on2.p (differs from $prefix-on1.p)"
  mapfile -t lines < <(
    grep -F -- "fof('$member" "$on1" | grep -F -- "($tptp_bool(" || true
  )
  [ "${#lines[@]}" -eq 1 ] ||
    fail "bool bridge in $prefix-on1.p (expected one; found ${#lines[@]})"
  [ "$(printf '%s\n' "${lines[0]#*, axiom, }" | canonical_ids line)" = "$tptp_bridge" ] ||
    fail "bool bridge in $prefix-on1.p (${lines[0]}; expected the formula up to fresh identifiers: $tptp_bridge)"
  out=$off
  forbid_line "bridge in $prefix-off.p" "fof('$member"
}

check_on_off_on bridge
check_on_off_on bridge-closure

echo "membership bridge translation assertions passed"
