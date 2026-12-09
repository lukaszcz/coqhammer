#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the compilations of guard_expansion_bounds.v whose outputs and
# decision logs are in the directory $1: out-<limit> and log-<limit>, for the
# stack limits 16384 and 32768, and the standard output and error out-<run>
# and err-<run> of the runs "unset", with no decision log, and "unwritable",
# with the decision log $1/missing/log in a directory that does not exist.
# Each output is split at the lines "guard_bounds: <part> <declaration>" the
# file prints: the part "on" is translated with Hammer MembershipBridge set
# and every other option at its default, the parts "ab" and "ba" translate
# the two families of one cycle, each starting from a different family, the
# part "prim" translates literals of primitive integers, and the parts
# "off", "ab-off" and "ba-off" translate with Hammer MembershipBridge unset,
# the last two as "ab" and "ba".
set -euo pipefail

dir=$1
assert_context=guard_expansion_bounds
bundle_marker='guard_bounds: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=guard_expansion_bounds
limits='16384 32768'

# The typing axiom of the constant <constant> of the bundle of <part>
# <declaration> is its membership in the typing atom of <type>.
require_atom_typing() {
  require_bundle_axiom "$1" "$2" "\$_typeof_$m.$3" "((\$HasType @ $m.$3) @ $m.$4)"
}

# The axiom <name> of the bundle of <part> <declaration> holds <text>.
require_axiom_text() {
  read_bundle_axiom "$1" "$2" "$3"
  require_text "$current $3" "$line" "$4"
}

# The axiom <name> of the bundle of <part> <declaration> does not hold <text>.
forbid_axiom_text() {
  read_bundle_axiom "$1" "$2" "$3"
  forbid_text "$current $3" "$line" "$4"
}

# Writes the bundle of <part> <declaration> to the file <file>, up to fresh
# identifiers and the order of its axioms.
canonical_bundle() {
  bundle "$1" "$2"
  grep -v '^_HAMMER' "$out" | canonical_ids line | LC_ALL=C sort > "$3"
}

# The membership bridge of [Byte.byte].
byte_bridge='^\$_member_[0-9]+: !\[([^ ]+) : \$Any\]: \(\(\(<=> @ \(\(\$HasType @ \1\) @ Corelib\.Init\.Byte\.byte\)\) @ '

# No axiom of the bundle of <part> <declaration> but the membership bridge of
# [Byte.byte] holds a typing atom at [Byte.byte], whatever its subject: the
# guard at [Byte.byte] is expanded wherever the bundle states it.
forbid_byte_atoms() {
  local atoms
  bundle "$1" "$2"
  atoms=$(
    { grep -Ev "$byte_bridge" "$out" || true; } |
    awk '
      {
        rest = $0
        while ((start = index(rest, "($HasType @ ")) > 0) {
          rest = substr(rest, start + length("($HasType @ "))
          depth = 0
          for (stop = 1; stop <= length(rest); stop++) {
            c = substr(rest, stop, 1)
            if (c == "(") depth++
            else if (c == ")" && depth-- == 0) break
          }
          if (index(substr(rest, stop), ") @ Corelib.Init.Byte.byte)") == 1) {
            print substr($0, 1, index($0, ":") - 1)
            next
          }
        }
      }')
  [ -z "$atoms" ] ||
    fail "$current (a typing atom at Byte.byte in the axioms: $atoms)"
}

# The axiom of the bundle of <part> <declaration> whose name begins with
# <prefix> holds the expansion of the guard at [Byte.byte], whose last tag is
# [xff], and no other axiom of the bundle holds the typing atom of
# [Byte.byte] ([forbid_byte_atoms]).
require_byte_expansion() {
  forbid_byte_atoms "$1" "$2"
  read_unique_line "$current axiom $3" "$3"
  require_text "$current $3" "$unique_line" ' = Corelib.Init.Byte.xff)'
}

# The log line of the demotion of the instance of <declaration> at
# <parameters> for <reason>.
decision() {
  printf 'class\t%s\t%s\t%s\n' "$1" "$2" "$3"
}

# The lines of the log of the compilation under <limit>, with no repetition;
# none when no line was written and the log does not exist.
decisions() {
  if [ -f "$dir/log-$1" ]; then
    LC_ALL=C sort -u "$dir/log-$1"
  fi
}

for limit in $limits; do
  [ -s "$dir/out-$limit" ] || fail "no output under the stack limit $limit"
done

# A decision log that cannot be written changes no output: its lines are
# dropped, with one warning on the standard error naming the file.
[ -s "$dir/out-unset" ] || fail "no output with no decision log"
cmp -s "$dir/out-unset" "$dir/out-unwritable" ||
  fail "the output with an unwritable decision log differs from the output with none: $(
    diff "$dir/out-unset" "$dir/out-unwritable" | head -n 4)"
warnings=$(grep -Fc -- "$dir/missing/log" "$dir/err-unwritable" || true)
[ "$warnings" -eq 1 ] ||
  fail "an unwritable decision log (expected one warning naming it; found $warnings)"
if grep -Fq COQHAMMER_STAGE_R_LOG "$dir/err-unset"; then
  fail "no decision log (a warning about the decision log was printed)"
fi

# Both compilations translate every declaration to the same axioms, up to
# fresh identifiers: the expansions stay within the bounds whatever the
# stack.
for limit in $limits; do
  grep -E "^(\\\$|_HAMMER|$bundle_marker)" "$dir/out-$limit" |
    canonical_ids line > "$scratch/canon-$limit"
done
cmp -s "$scratch/canon-16384" "$scratch/canon-32768" ||
  fail "the outputs under the two stack limits differ beyond fresh identifiers: $(
    diff "$scratch/canon-16384" "$scratch/canon-32768" | head -n 4)"

for limit in $limits; do
  all=$dir/out-$limit
  log=$(decisions "$limit")

  # [loopE] is on a cycle, with and without the membership bridge: its
  # guard is the typing atom, its constructor stays applied to its field in
  # a term, its match has an equation per constructor, and its structural
  # axioms are emitted.
  for part in on off; do
    require_atom_typing "$part" le0 le0 loopE
    require_bundle_axiom "$part" lrolled "\$_def_$m.lrolled" \
      "($m.lrolled = ($m.rollE @ ((((Corelib.Init.Logic.ex_intro @ $m.loopE) @ \$_lam_#1) @ $m.baseE) @ Corelib.Init.Logic.I)))"
    require_atom_typing "$part" lrolled lrolled loopE
    bundle "$part" lbase
    require_line "$current baseE equation" "\$_def_$m.lbase\$baseE: "
    require_line "$current rollE equation" "\$_def_$m.lbase\$rollE: "
    require_axiom_text "$part" loopE "\$_inversion_$m.loopE" \
      "((\$HasType @ X#1) @ $m.loopE)"
    require_axiom_text "$part" loopE "\$_inversion_$m.loopE" \
      "((\$HasType @ var_0_\$Anonymous_#2) @ $m.loopE)"
    require_line "$current discrimination" \
      "\$_discrim_$m.baseE\$$m.rollE: "
  done

  # The payload of [pnest] holds the expansion of the refinement its
  # predicate is instantiated with: the instance stays a subset.
  require_axiom_text on pnest "\$_typeof_$m.pnest" \
    "((& @ ((\$HasType @ $m.pnest) @ Corelib.Init.Datatypes.nat)) @ ?["
  require_axiom_text on pnest "\$_typeof_$m.pnest" \
    "@ Corelib.Init.Datatypes.nat)) @ ((Corelib.Init.Peano.lt @ "
  require_axiom_text on pnest "\$_typeof_$m.pnest" ") @ $m.pnest))) @ "
  # Instantiated with a payload past the budget, [pbox] is regular.
  require_bundle_axiom on pheavy "\$_typeof_$m.pheavy" \
    "((\$HasType @ $m.pheavy) @ ($m.pbox @ \$_lam_#1))"

  # The expansion of [E6] is within the budget and that of [E7] past it,
  # with and without the membership bridge: [E6] stays an enumeration, [E7]
  # is regular, and the typing of [x7] is smaller than that of [x6] instead
  # of twice its size.
  for part in on off; do
    require_axiom_text "$part" x6 "\$_typeof_$m.x6" " = $m.c5)"
    six=${#line}
    require_atom_typing "$part" x7 x7 E7
    [ "${#line}" -lt "$six" ] ||
      fail "$part:x7 (the typing of x7 is not smaller than that of x6)"
  done

  # The subset candidate [usub] is on a cycle: its construction, its partial
  # application and its match all have its ordinary constructor, and its
  # structural axioms are emitted.
  require_bundle_axiom on ubuild "\$_def_$m.ubuild" \
    "($m.ubuild = ($m.mku @ Corelib.Init.Datatypes.O))"
  require_bundle_axiom on upart "\$_def_$m.upart" \
    "($m.upart = ($m.mku @ (Corelib.Init.Datatypes.S @ Corelib.Init.Datatypes.O)))"
  require_bundle_axiom on ufield "\$_def_$m.ufield\$mku" \
    "![var_0_n_#1 : \$Any]: ((($m.ufield @ ($m.mku @ var_0_n_#1)) = var_0_n_#1))"
  bundle on usub
  require_line "$current inversion" "\$_inversion_$m.usub: "
  require_line "$current injectivity" "\$_inj_$m.mku: "

  # The index pattern of [W] at [wtriv] is counted once simplified, as the
  # expansion emits it: the instance stays an enumeration.
  require_bundle_axiom on wtriv "\$_typeof_$m.wtriv" \
    "((& @ ($m.wtriv = (($m.w @ \$_lam_#1) @ Corelib.Init.Datatypes.O))) @ ((& @ (Corelib.Init.Datatypes.O = Corelib.Init.Datatypes.O)) @ (Corelib.Init.Datatypes.O = Corelib.Init.Datatypes.O)))"

  # [IxT] is past the budget at its formal parameter and within it at
  # [IxT (fun _ => 0)]: the instance takes the verdict of the declaration.
  # Its constructor stays applied in a term, its guard is the typing atom,
  # its match has the equation of the constructor, and the structural axioms
  # of the declaration are stated.
  require_bundle_axiom on ix0 "\$_def_$m.ix0" \
    "($m.ix0 = (((($m.ixc @ \$_lam_#1) @ Corelib.Init.Datatypes.O) @ (Corelib.Init.Datatypes.S @ Corelib.Init.Datatypes.O)) @ $m.ix_lt))"
  require_bundle_axiom on ixu "\$_typeof_$m.ixu" \
    "((\$HasType @ $m.ixu) @ ((($m.IxT @ \$_lam_#1) @ Corelib.Init.Datatypes.O) @ Corelib.Init.Datatypes.O))"
  require_axiom_text on ixget "\$_def_$m.ixget\$ixc" "(($m.ixget @ ((($m.ixc @ "
  bundle on IxT
  require_line "$current inversion" "\$_inversion_$m.IxT: "
  require_line "$current injectivity" "\$_inj_$m.ixc: "

  # [L] occurs as a term in its own payload and is on a cycle through its
  # bridge: its guard is the typing atom, and it has no bridge.  Without the
  # membership bridge it is on no cycle, and its guard is expanded.
  require_atom_typing on xl xl L
  bundle on xl
  forbid_line "$current bridge" '$_member_'
  require_bundle_axiom off xl "\$_typeof_$m.xl" \
    "((| @ ((& @ ($m.xl = $m.l0)) @ \$True)) @ ((& @ ($m.xl = $m.l1)) @ (Corelib.Init.Logic.inhabited @ $m.L)))"

  # [Lp] is on a cycle through the lifted proposition of its payload: its
  # guard is the typing atom, its constructor stays applied to its field in
  # a term, its match has an equation per constructor, and its structural
  # axioms are emitted.
  require_atom_typing on lpx lpx Lp
  require_atom_typing on lpc lpc Lp
  require_axiom_text on lpc "\$_def_$m.lpc" "($m.lpc = ($m.lp1 @ (($m.hold @ "
  bundle on lpm
  require_line "$current lp0 equation" "\$_def_$m.lpm\$lp0: "
  require_line "$current lp1 equation" "\$_def_$m.lpm\$lp1: "
  require_axiom_text on Lp "\$_inversion_$m.Lp" "((\$HasType @ X#1) @ $m.Lp)"
  require_line "$current discrimination" "\$_discrim_$m.lp0\$$m.lp1: "

  # The expansion of [F6] holds 63 lifted propositions, one per expansion
  # of the guards below it, and is within the budget; that of [F7] is past
  # it.
  require_bundle_axiom on y6 "\$_typeof_$m.y6" \
    "((| @ ((& @ ($m.y6 = $m.g6a)) @ \$True)) @ ((& @ ($m.y6 = $m.g6b)) @ ($m.holds @ \$_prop_#1)))"
  bundle on y6
  lifts=$(grep -c '^\$_prop_[0-9]*: ' "$out" || true)
  [ "$lifts" -eq 63 ] || fail "$current (expected 63 lifted propositions; found $lifts)"
  require_atom_typing on y7 y7 F7

  # [Llet] and [Lcast] are on cycles through the let and the cast of their
  # payloads.
  require_atom_typing on xlet xlet Llet
  require_atom_typing on xcast xcast Lcast

  # The expansion of [Ha4] holds 40 unfolding axioms of lets, one per
  # expansion of a guard below it, and is within the budget; that of [Ha5]
  # is past it.  So with the 126 lets of [Hl6] and the 126 casts of [Hc6] in
  # term position, and [Hl7] and [Hc7].
  for chain in 'xha4 ha4b let 40 xha5 Ha5' 'xhl6 hl6b let 126 xhl7 Hl7' \
               'xhc6 hc6b cast 126 xhc7 Hc7'; do
    read -r within ctor lift count past family <<< "$chain"
    require_axiom_text on "$within" "\$_typeof_$m.$within" \
      "($m.$within = $m.$ctor)"
    bundle on "$within"
    found=$(grep -c '^\$_def_\$_'"$lift"_ "$out" || true)
    [ "$found" -eq "$count" ] ||
      fail "$current (expected $count unfolding axioms of the lift \$_${lift}_; found $found)"
    require_atom_typing on "$past" "$past" "$family"
  done

  # [Lt] is on a cycle through the variable of the let of its payload, with
  # and without its membership bridge.
  require_atom_typing on xlt xlt Lt
  require_atom_typing off xlt xlt Lt

  # The expansion of [Hd6] holds 63 definitions of lets whose value is a
  # function, one per expansion of a guard below it, each the lifting of the
  # function under the name of the let, and is within the budget; that of
  # [Hd7] is past it.
  require_axiom_text on xhd6 "\$_typeof_$m.xhd6" "($m.xhd6 = $m.hd6b)"
  bundle on xhd6
  found=$(grep -c '^\$_def_\$_let_' "$out" || true)
  [ "$found" -eq 63 ] ||
    fail "$current (expected 63 definitions of lets; found $found)"
  require_atom_typing on xhd7 xhd7 Hd7

  # The membership bridge of [Wb T] under the let of the payload of [Hw<k>]
  # is built at each conversion of the let, and emitted unless building it
  # mints a lift: [Hw5] is within the budget, its bundle holding the one
  # bridge of the let of [Hw1], and [Hw6] past it.
  require_axiom_text on xhw5 "\$_typeof_$m.xhw5" "($m.xhw5 = $m.hw5b)"
  bridges=$(grep -c '^\$_member_' "$out" || true)
  [ "$bridges" -eq 1 ] ||
    fail "$current (expected one membership bridge; found $bridges)"
  require_atom_typing on xhw6 xhw6 Hw6

  # The 26 nested lets of the payload of [eb1] are each lifted once.
  require_axiom_text on xeb "\$_typeof_$m.xeb" "($m.xeb = $m.eb1)"
  bundle on xeb
  found=$(grep -c '^\$_def_\$_let_' "$out" || true)
  [ "$found" -eq 26 ] ||
    fail "$current (expected 26 definitions of lets; found $found)"

  # The guards at [Hb8], [Hb2] and [Hb1] stay expanded, and so does the guard
  # at [Byte.byte] in their bundles: in the unfolding axiom of the lifted
  # type of [f] in [Hb8] and [Hb1], and in the typing of [xhb2].
  for part_decl in 'on xhb8 hb8b $_type_' "on xhb2 hb2b \$_typeof_$m.xhb2:" \
                   'on xhb1 hb1b $_arrow_' 'off xhb1 hb1b $_arrow_'; do
    read -r part decl ctor axiom <<< "$part_decl"
    require_axiom_text "$part" "$decl" "\$_typeof_$m.$decl" \
      "($m.$decl = $m.$ctor)"
    require_byte_expansion "$part" "$decl" "$axiom"
  done

  # The expansion of [Hn5], whose let holds a case on an argument of a
  # branch of a case, is within the budget; that of [Hn6] is past it.
  require_axiom_text on xhn5 "\$_typeof_$m.xhn5" "($m.xhn5 = $m.hn5b)"
  require_atom_typing on xhn6 xhn6 Hn6

  # The expansion of [Hp2] holds 14 constructor patterns whose parameter is
  # a lifted proposition, two per conversion of a let, and is within the
  # budget; that of [Hp3] is past it.
  require_axiom_text on xhp2 "\$_typeof_$m.xhp2" "($m.xhp2 = $m.hp2b)"
  bundle on xhp2
  found=$(grep -c '^\$_def_\$_let_.*Specif\.\(left\|right\) @ \$_prop_' \
            "$out" || true)
  [ "$found" -eq 14 ] ||
    fail "$current (expected 14 patterns with a lifted parameter; found $found)"
  require_atom_typing on xhp3 xhp3 Hp3

  # The expansion of [Hs3] holds 21 lifted functions, one per conversion of
  # a let, whose symbol the type of the variable of the function mentions,
  # and is within the budget; that of [Hs4] is past it.
  require_axiom_text on xhs3 "\$_typeof_$m.xhs3" "($m.xhs3 = $m.hs3b)"
  bundle on xhs3
  lifts=$(grep -c '^\$_lam_[0-9]*: ' "$out" || true)
  [ "$lifts" -eq 21 ] ||
    fail "$current (expected 21 lifted functions; found $lifts)"
  require_atom_typing on xhs4 xhs4 Hs4

  # The function of the payload of [Hi3] is lifted once, and holds 39 lifted
  # propositions, three per conversion of an index of [Ib]: the guard at
  # [Hi3] is within the budget, and that at [Hi4] past it.
  require_axiom_text on xhi3 "\$_typeof_$m.xhi3" "($m.xhi3 = $m.hi3b)"
  bundle on xhi3
  lifts=$(grep -c '^\$_lam_[0-9]*: ' "$out" || true)
  [ "$lifts" -eq 1 ] ||
    fail "$current (expected one lifted function; found $lifts)"
  lifts=$(grep -c '^\$_prop_[0-9]*: ' "$out" || true)
  [ "$lifts" -eq 39 ] ||
    fail "$current (expected 39 lifted propositions; found $lifts)"
  require_atom_typing on xhi4 xhi4 Hi4

  # The ordinary types over [Byte.byte] keep their classes: the typings of
  # [xvrec] and [xvsel] hold the expansion of the guard at [Byte.byte], that
  # of [xvnat] the guard at [nat], and that of [xvfun] the tags of [bool].
  require_byte_expansion on xvrec "\$_typeof_$m.xvrec: "
  require_byte_expansion on xvsel "\$_typeof_$m.xvsel: "
  require_axiom_text on xvnat "\$_typeof_$m.xvnat" \
    "((\$HasType @ $m.xvnat) @ Corelib.Init.Datatypes.nat)"
  forbid_byte_atoms on xvnat
  require_axiom_text on xvfun "\$_typeof_$m.xvfun" \
    "($m.xvfun = Corelib.Init.Datatypes.true)"
  forbid_byte_atoms on xvfun

  # The guard at the [sumbool] of the decider [vdec] stays expanded.
  require_axiom_text on vdec "\$_typeof_$m.vdec\$applied" \
    " = ((Corelib.Init.Specif.left @ "

  # The expansion of [Q3] holds 7 lifted cases over the erased proof, one per
  # expansion of the guards below it, and is within the budget; that of [Q4]
  # is past it.
  require_bundle_axiom on xq3 "\$_typeof_$m.xq3" \
    "((| @ ((& @ ($m.xq3 = $m.q3a)) @ \$True)) @ ((& @ ($m.xq3 = $m.q3b)) @ ((=> @ $m.pw) @ \$_case_$m.pw\$#1)))"
  bundle on xq3
  lifts=$(grep -c '^\$_case_.*\$link: ' "$out" || true)
  [ "$lifts" -eq 7 ] || fail "$current (expected 7 lifted cases; found $lifts)"
  require_atom_typing on xq4 xq4 Q4

  # The guard at [U], whose payload the translation cannot read, is its
  # typing atom inside the expansion of the guard at [T].
  require_bundle_axiom on xt "\$_typeof_$m.xt" \
    "((| @ ((& @ ($m.xt = $m.t0)) @ \$True)) @ ((& @ ($m.xt = $m.t1)) @ ?[var_0_\$Anonymous_#1 : \$Any]: (((& @ ((\$HasType @ var_0_\$Anonymous_#1) @ $m.U)) @ \$True))))"

  # Each literal of a primitive integer has a constant of its own: the 32 of
  # [pj1], whose conversion the walk of the guard at [pR] was the first to
  # read, are distinct, that of [pk] is none of them, and no bound variable
  # of the part has the number of a literal.
  bundle prim pk
  read_unique_line "$current definition" "\$_def_$m.pk: "
  literal=${unique_line#"\$_def_$m.pk: ($m.pk = "}
  literal=${literal%)}
  [[ $literal =~ ^unsupported__[0-9]+$ ]] ||
    fail "$current (the definition of pk is not a literal: $unique_line)"
  bundle prim pJ
  literals=$(grep -o 'unsupported__[0-9]*' "$out" | LC_ALL=C sort -u)
  [ "$(printf '%s\n' "$literals" | wc -l)" -eq 32 ] ||
    fail "$current (expected the 32 literals of pj1; found: $literals)"
  if printf '%s\n' "$literals" | grep -Fxq -- "$literal"; then
    fail "$current (the literal of pk, $literal, is also a literal of pj1)"
  fi
  awk -v marker="${bundle_marker}prim " '
    index($0, marker) == 1 { inside = 1; next }
    index($0, "'"$bundle_marker"'") == 1 { inside = 0 }
    inside' "$all" > "$scratch/prim"
  numbers=$(grep -o 'unsupported__[0-9]*' "$scratch/prim" |
    sed 's/^unsupported__//' | LC_ALL=C sort -u)
  bound=$(grep -Eo '[!?]\[[^] ]+ :' "$scratch/prim" | grep -v CANONICAL |
    grep -Eo '[0-9]+ :$' | sed 's/ :$//' | LC_ALL=C sort -u)
  shared=$(LC_ALL=C comm -12 <(printf '%s\n' "$numbers") <(printf '%s\n' "$bound"))
  [ -z "$shared" ] ||
    fail "prim (a literal shares its number with a bound variable: $shared)"

  # The largest expansions among the extraction fixtures stay expanded.
  require_axiom_text on by0 "\$_typeof_$m.by0" \
    "($m.by0 = Corelib.Init.Byte.x00)"
  require_axiom_text on by0 "\$_typeof_$m.by0" \
    "($m.by0 = Corelib.Init.Byte.xff)"
  forbid_axiom_text on by0 "\$_typeof_$m.by0" '$HasType'
  require_axiom_text on sb0 "\$_typeof_$m.sb0" \
    "($m.sb0 = ((Corelib.Init.Specif.left @ "
  require_bundle_axiom on sg0 "\$_typeof_$m.sg0" \
    "((& @ ((\$HasType @ $m.sg0) @ Corelib.Init.Datatypes.nat)) @ ((Corelib.Init.Peano.lt @ Corelib.Init.Datatypes.O) @ $m.sg0))"

  # Both families of the cycle are regular, from either end, with and
  # without the membership bridge.
  for part in ab ba ab-off ba-off; do
    require_atom_typing "$part" ca1 ca1 cycA
    require_atom_typing "$part" cb1 cb1 cycB
    bundle "$part" isa0
    require_line "$current a1 equation" "\$_def_$m.isa0\$a1: "
    bundle "$part" isb0
    require_line "$current b1 equation" "\$_def_$m.isb0\$b1: "
    bundle "$part" cycA
    require_line "$current inversion" "\$_inversion_$m.cycA: "
    bundle "$part" cycB
    require_line "$current inversion" "\$_inversion_$m.cycB: "
  done
  # The order of discovery does not change any axiom.
  for suffix in '' -off; do
    for decl in cycA cycB ca1 cb1 isa0 isb0; do
      canonical_bundle "ab$suffix" "$decl" "$scratch/ab"
      canonical_bundle "ba$suffix" "$decl" "$scratch/ba"
      cmp -s "$scratch/ab" "$scratch/ba" ||
        fail "$decl (the bundles of the parts ab$suffix and ba$suffix differ beyond fresh identifiers)"
    done
  done

  # The log holds one kind of line per demoted instance, and none for an
  # instance that stays expanded, such as [pR], [E6], [F6], [Q3], [Ha4],
  # [Hd6], [Hw5], [Eb], [Hb8], [Hb2], [Hb1], [Hn5], [Hp2], [Hs3], [Hi3],
  # [Vrec], [vsel], [vnat], [vfun] and the [sumbool] of [vdec], or for one
  # the translation cannot read, such as [U].
  expected=$(
    {
      decision "$m.E7" '[]' budget
      decision "$m.F7" '[]' budget
      decision "$m.Ha5" '[]' budget
      decision "$m.Hc7" '[]' budget
      decision "$m.Hd7" '[]' budget
      decision "$m.Hl7" '[]' budget
      decision "$m.Hn6" '[]' budget
      decision "$m.Hp3" '[]' budget
      decision "$m.Hs4" '[]' budget
      decision "$m.Hi4" '[]' budget
      decision "$m.Hw6" '[]' budget
      decision "$m.IxT" '[^[v_CANONICAL_0 : Corelib.Init.Datatypes.nat]: (Corelib.Init.Datatypes.O)]' budget
      decision "$m.IxT" '[v_CANONICAL_0] in [v_CANONICAL_0 : (Prod (v_CANONICAL_1 : Corelib.Init.Datatypes.nat)Corelib.Init.Datatypes.nat)]' budget
      decision "$m.cycA" '[]' cycle
      decision "$m.cycB" '[]' cycle
      decision "$m.L" '[]' cycle
      decision "$m.Lcast" '[]' cycle
      decision "$m.Llet" '[]' cycle
      decision "$m.Lp" '[]' cycle
      decision "$m.Q4" '[]' budget
      decision "$m.loopE" '[]' cycle
      decision "$m.Lt" '[]' cycle
      decision "$m.pbox" "[^[v_CANONICAL_0 : Corelib.Init.Datatypes.nat]: (((& @ ?[v_CANONICAL_1 : $m.E6]: (\$True)) @ ?[v_CANONICAL_1 : $m.E6]: (\$True)))]" budget
      decision "$m.usub" '[]' cycle
    } | LC_ALL=C sort)
  [ "$log" = "$expected" ] ||
    fail "log under the stack limit $limit (expected the lines:
$expected
found:
$log)"
done
