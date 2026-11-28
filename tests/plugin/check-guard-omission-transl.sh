#!/usr/bin/env bash
# Checks the output of guard_omission_transl.v ($1) and the problems it dumps
# into the directory $2.  The output is split into parts at the lines
# "guard_omission: <part>" the file prints.
set -euo pipefail
shopt -s extglob

all=$1
dumps=$2
assert_context=guard_omission_transl
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=guard_omission_transl
nat=Corelib.Init.Datatypes.nat

# Point $out at the part <name> of the output.
part() {
  current_part=$1
  select_section "$all" "guard_omission: " "$1"
}

# Reads, from the current part, the line of the axiom <name> into $line, its
# leading universal binders, which must be <nbinders>, into the array
# binders, and the formula under them into $body.
read_axiom() {
  local name=$1
  local nbinders=$2
  local prefix
  read_unique_line "$name in $current_part" "$name: "
  line=$unique_line
  prefix=$(printf '%s\n' "$line" | grep -Eo '^[^ ]+: (!\[[^ ]+ : \$Any\]: \()*')
  body=${line#"$prefix"}
  parse_binders "$name in $current_part" "$prefix" universal "$nbinders" binders
}

# The text with <k> replaced by the k-th binder of the axiom read last.
instantiate() {
  local text=$1
  local k
  for k in "${!binders[@]}"; do
    text=${text//<$((k + 1))>/${binders[$k]}}
  done
  printf '%s\n' "$text"
}

# The inversion axiom of <family> in the part <name> has <nbinders> outer
# binders, and its formula under them is the chain of exactly the given
# antecedents, in order, before its consequent.  An antecedent is written
# with <k> for the k-th outer binder.  The consequent, without the closing
# parentheses of the chain, is left in $consequent with its fresh identifiers
# renamed (canonical_ids).
require_inverse() {
  local name=$1
  local family=$2
  local nbinders=$3
  shift 3
  local chain= antecedent rest
  part "$name"
  read_axiom "\$_inversion_$family" "$nbinders"
  for antecedent in "$@"; do
    chain+="((=> @ $(instantiate "$antecedent")) @ "
  done
  [[ $body == "$chain"* ]] ||
    fail "$family inverse in $name (the formula does not begin with: $chain)"
  rest=${body#"$chain"}
  [[ $rest != "((=> @ "* ]] ||
    fail "$family inverse in $name (an antecedent follows: $chain)"
  rest=${rest%%+(\))}
  consequent=$(printf '%s\n' "$rest" | canonical_ids line)
}

# The inverse of <family>, with <nbinders> outer binders, by default and with
# the switch off: by default its antecedents are the first list, the
# propositional premises, the guards of the indices that keep theirs and the
# guard of the subject; with the switch off they are
# the second list, every outer guard back in front of them.  The consequent
# is the same in both.  The two lists are separated by "--".
require_omitted() {
  local family=$1
  local nbinders=$2
  shift 2
  local -a default_chain=()
  local default_consequent
  while [ "$1" != -- ]; do default_chain+=("$1"); shift; done
  shift
  require_inverse default "$family" "$nbinders" "${default_chain[@]}"
  default_consequent=$consequent
  require_inverse off "$family" "$nbinders" "$@"
  [ "$consequent" = "$default_consequent" ] ||
    fail "$family inverse (the consequent differs with the switch off:
$default_consequent
$consequent)"
}

require_omitted "$m.vec" 3 \
  "((\$HasType @ <3>) @ (($m.vec @ <1>) @ <2>))" -- \
  "((\$HasType @ <1>) @ Type)" \
  "((\$HasType @ <2>) @ $nat)" \
  "((\$HasType @ <3>) @ (($m.vec @ <1>) @ <2>))"

require_omitted "$m.fin" 2 \
  "((\$HasType @ <2>) @ ($m.fin @ <1>))" -- \
  "((\$HasType @ <1>) @ $nat)" \
  "((\$HasType @ <2>) @ ($m.fin @ <1>))"

require_omitted "$m.ev" 1 \
  "($m.ev @ <1>)" -- \
  "((\$HasType @ <1>) @ $nat)" \
  "($m.ev @ <1>)"

require_omitted Corelib.Init.Datatypes.list 2 \
  "((\$HasType @ <2>) @ (Corelib.Init.Datatypes.list @ <1>))" -- \
  "((\$HasType @ <1>) @ Type)" \
  "((\$HasType @ <2>) @ (Corelib.Init.Datatypes.list @ <1>))"

# A parameter of product type, guarded through a lifted arrow, and an index
# at the type variable.
require_omitted "$m.holds" 3 \
  "((($m.holds @ <1>) @ <2>) @ <3>)" -- \
  "((\$HasType @ <1>) @ Type)" \
  "((\$HasType @ <2>) @ ((\$_arrow @ <1>) @ Prop))" \
  "((\$HasType @ <3>) @ <1>)" \
  "((($m.holds @ <1>) @ <2>) @ <3>)"

# The type of the proof parameter h : 0 < n is a premise, kept; h itself has
# no binder.
require_omitted "$m.below" 2 \
  "((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ <1>)" \
  "(($m.below @ <1>) @ <2>)" -- \
  "((\$HasType @ <1>) @ $nat)" \
  "((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ <1>)" \
  "((\$HasType @ <2>) @ $nat)" \
  "(($m.below @ <1>) @ <2>)"

# The guard of the bool variable given as the argument: the expanded
# disjunction over the constructors of bool.
bool_guard() {
  printf '%s\n' "((| @ ((& @ ($1 = Corelib.Init.Datatypes.true)) @ \$True)) @ ((& @ ($1 = Corelib.Init.Datatypes.false)) @ \$True))"
}

require_omitted "$m.flagged" 2 \
  "((\$HasType @ <2>) @ ($m.flagged @ <1>))" -- \
  "$(bool_guard '<1>')" \
  "((\$HasType @ <2>) @ ($m.flagged @ <1>))"

# The proof field of pack is erased from the constructor term; its
# proposition stays in the consequent with the guards of the other fields.
require_omitted "$m.packet" 2 \
  "((\$HasType @ <2>) @ ($m.packet @ <1>))" -- \
  "((\$HasType @ <1>) @ $nat)" \
  "((\$HasType @ <2>) @ ($m.packet @ <1>))"
# The field n of pack is the index, solved: the index stands for it, in its
# guard too, and the inverse states no equation of the index.
part default
read_axiom "\$_inversion_$m.packet" 2
index=${binders[0]}
parse_binders "packet inverse fields" "$line" existential 2 packet_fields
last_field=${packet_fields[1]}
require_text "packet inverse keeps the erased proposition" "$line" \
  "((& @ ((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ $index))"
require_text "packet inverse guards the solved field at the index" "$line" \
  "@ ((& @ ((\$HasType @ $index) @ $nat)) @ ?[${packet_fields[0]} : \$Any]: "
require_text "packet inverse keeps the field guards" "$line" \
  "?[$last_field : \$Any]: (((& @ ((\$HasType @ $last_field) @ $nat))"
require_text "packet inverse writes pack without its proof field" "$line" \
  "((($m.pack @ $index) @ ${packet_fields[0]}) @ ${packet_fields[1]}))"
forbid_text "packet inverse states no equation of the index" "$line" \
  "($index = "

# With the simplification unset, every field of pack has a witness.
part unsimplified
read_axiom "\$_inversion_$m.packet" 2
parse_binders "packet inverse fields" "$line" existential 3 packet_fields
require_text "packet inverse keeps the proposition of the erased field" "$line" \
  "((& @ ((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ ${packet_fields[0]}))"
require_text "packet inverse keeps the field guards" "$line" \
  "?[${packet_fields[2]} : \$Any]: (((& @ ((\$HasType @ ${packet_fields[2]}) @ $nat))"
require_text "packet inverse writes pack without its proof field" "$line" \
  "((($m.pack @ ${packet_fields[0]}) @ ${packet_fields[1]}) @ ${packet_fields[2]}))"

# The subject guard is expanded, and an index that solves a constructor
# argument of the expansion keeps its guard: the expansion reads the index as
# typed, and the consequent states the guard of the argument.  The parameter
# A of single loses its guard.
require_omitted "$m.tagged" 2 \
  "$(bool_guard '<1>')" \
  "((& @ (<2> = ($m.tag @ <1>))) @ \$True)" -- \
  "$(bool_guard '<1>')" \
  "((& @ (<2> = ($m.tag @ <1>))) @ \$True)"

require_omitted "$m.single" 3 \
  "((\$HasType @ <2>) @ <1>)" \
  "((& @ (<3> = (($m.single_intro @ <1>) @ <2>))) @ (<2> = <2>))" -- \
  "((\$HasType @ <1>) @ Type)" \
  "((\$HasType @ <2>) @ <1>)" \
  "((& @ (<3> = (($m.single_intro @ <1>) @ <2>))) @ (<2> = <2>))"

positive_guard="((& @ (<2> = ($m.positive_intro @ <1>))) @ ((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ <1>))"
require_omitted "$m.positive" 2 \
  "((\$HasType @ <1>) @ $nat)" "$positive_guard" -- \
  "((\$HasType @ <1>) @ $nat)" "$positive_guard"

# The first index solves b; the second, fixed by closed terms, loses its
# guard.
pair_guard="((| @ ((& @ (<3> = ($m.pair_on @ <1>))) @ (<2> = Corelib.Init.Datatypes.true))) @ ((& @ (<3> = ($m.pair_off @ <1>))) @ (<2> = Corelib.Init.Datatypes.false)))"
require_omitted "$m.pair_tag" 3 \
  "$(bool_guard '<1>')" "$pair_guard" -- \
  "$(bool_guard '<1>')" "$(bool_guard '<2>')" "$pair_guard"

# An index fixed by closed terms only keeps no guard.
reflects_guard="((| @ ((& @ (<3> = ($m.reflects_true @ <1>))) @ ((& @ <1>) @ (<2> = Corelib.Init.Datatypes.true)))) @ ((& @ (<3> = ($m.reflects_false @ <1>))) @ ((& @ (~ @ <1>)) @ (<2> = Corelib.Init.Datatypes.false))))"
require_omitted "$m.reflects" 3 \
  "$reflects_guard" -- \
  "((\$HasType @ <1>) @ Prop)" "$(bool_guard '<2>')" "$reflects_guard"

# A family that is a subset at its declaration has no inversion axiom.
for name in default off; do
  part "$name"
  forbid_line "bounded inverse in $name" "\$_inversion_$m.bounded: "
done

# Two constructors of different arities.
require_omitted Stdlib.Lists.List.Add 4 \
  "((((Stdlib.Lists.List.Add @ <1>) @ <2>) @ <3>) @ <4>)" -- \
  "((\$HasType @ <1>) @ Type)" \
  "((\$HasType @ <2>) @ <1>)" \
  "((\$HasType @ <3>) @ (Corelib.Init.Datatypes.list @ <1>))" \
  "((\$HasType @ <4>) @ (Corelib.Init.Datatypes.list @ <1>))" \
  "((((Stdlib.Lists.List.Add @ <1>) @ <2>) @ <3>) @ <4>)"

# Every other axiom keeps its guards: the typing of vcons, through its lifted
# product type, and a polymorphic lemma are the same with the switch off.
same_in_both() {
  local label=$1
  local prefix=$2
  local default_text
  part default
  read_unique_line "$label by default" "$prefix"
  default_text=$(printf '%s\n' "$unique_line" | canonical_ids line)
  part off
  read_unique_line "$label with the switch off" "$prefix"
  [ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$default_text" ] ||
    fail "$label (differs with the switch off)"
}

# Sets unique_line to the lifted type of vcons in the current part: the one
# lifted type its typing axiom names.
read_vcons_type() {
  local types
  read_unique_line "vcons typing in $current_part" "\$_typeof_$m.vcons: "
  types=$(printf '%s\n' "$unique_line" | grep -Eo '\$_type_[0-9]+' || true)
  [ "$(printf '%s\n' "$types" | grep -c .)" -eq 1 ] ||
    fail "vcons typing in $current_part (expected one lifted type; found: $types)"
  read_unique_line "vcons lifted type in $current_part" "$types: "
}

part default
read_vcons_type
require_text "vcons type keeps the guards of A and n" "$unique_line" \
  "(((=> @ ((\$HasType @ v_CANONICAL_0) @ Type)) @ ![v_CANONICAL_1 : \$Any]: (((=> @ ((\$HasType @ v_CANONICAL_1) @ $nat))"
vcons_type=$(printf '%s\n' "$unique_line" | canonical_ids line)
part off
read_vcons_type
[ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$vcons_type" ] ||
  fail "vcons lifted type (differs with the switch off)"
same_in_both "vcons typing" "\$_typeof_$m.vcons: "

part default
read_unique_line "polymorphic lemma" "$m.vec_poly: "
require_text "polymorphic lemma keeps the guards of A and n" "$unique_line" \
  "(((=> @ ((\$HasType @ 0_A) @ Type)) @ ![1_n : \$Any]: (((=> @ ((\$HasType @ 1_n) @ $nat))"
same_in_both "polymorphic lemma" "$m.vec_poly: "

# Under ClosureGuards the omission has no effect: the inverse, every variable
# guarded where it is bound, is the same with the omission off and on.
for family in vec ev; do
  part closure-off
  read_unique_line "$family closure inverse" "\$_inversion_$m.$family: "
  closure_off=$(printf '%s\n' "$unique_line" | canonical_ids line)
  part closure-on
  read_unique_line "$family closure inverse" "\$_inversion_$m.$family: "
  [ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$closure_off" ] ||
    fail "$family closure inverse (differs with the omission on)"
done
part closure-on
read_axiom "\$_inversion_$m.vec" 1
require_text "vec closure inverse guards its parameter" "$body" \
  "((=> @ ((\$HasType @ ${binders[0]}) @ Type))"
read_axiom "\$_inversion_$m.ev" 1
require_text "ev closure inverse guards its index" "$body" \
  "((=> @ ((\$HasType @ ${binders[0]}) @ $nat))"

# On, off and on in one process.  The conjecture is the same in the three
# problems, the two problems with the switch on agree up to fresh
# identifiers, and with the switch off the inverse of fin, under the same
# name, is the default one with the guard of its index back.
on1=$dumps/omission-on1.p
off=$dumps/omission-off.p
on2=$dumps/omission-on2.p
fin_prefix="fof('\$_inversion_$m.fin', axiom, "
for problem in "$on1" "$off" "$on2"; do
  [ -f "$problem" ] || fail "missing dump $problem"
done
out=$on1
read_unique_line "conjecture with the switch on" "fof('_HAMMER_GOAL', conjecture, "
conjecture=$unique_line
read_unique_line "fin inverse with the switch on" "$fin_prefix"
on_inverse=$unique_line
out=$off
require_exact_line "conjecture with the switch off" "fof('_HAMMER_GOAL', conjecture, " "$conjecture"
read_unique_line "fin inverse with the switch off" "$fin_prefix"
off_inverse=$unique_line
out=$on2
require_exact_line "conjecture with the switch on again" "fof('_HAMMER_GOAL', conjecture, " "$conjecture"
[ "$(canonical_ids file < "$on1")" = "$(canonical_ids file < "$on2")" ] ||
  fail "the two problems with the switch on differ beyond fresh identifiers"

read_tptp_binders "fin inverse with the switch on" "$on_inverse"
fin_index=${tptp_binders[0]}
fin_guard="cCorelib_2eInit_2eDatatypes_2enat___24t($fin_index)"
forbid_text "fin inverse with the switch on has no guard on its index" "$on_inverse" \
  "$fin_guard => ("
require_guards_inserted \
  "fin inverse with the switch off is the default one with the guard of $fin_index" \
  "$on_inverse" "$off_inverse" "$fin_guard"

echo "guard omission translation assertions passed"
