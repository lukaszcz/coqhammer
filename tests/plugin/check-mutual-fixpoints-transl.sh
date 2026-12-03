#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the output of mutual_fixpoints_transl.v ($1) and the problems it
# dumps into the directory $2, which also holds its decision log
# decisions.log.  The output is split at the lines
# "mutual_fixpoints: <part> <declaration>" the file prints: the part "on" is
# translated with Hammer MutualFixpoints set, "off" with it unset, and
# "again" with it set again in the same process.
set -euo pipefail

all=$1
dumps=$2
assert_context=mutual_fixpoints_transl
bundle_marker='mutual_fixpoints: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=mutual_fixpoints_transl
dt=Corelib.Init.Datatypes
O=$dt.O
S=$dt.S
x='var_0_$Anonymous_#1'
y='var_1_$Anonymous_#2'

# The lines of the files, or of stdin, with each lifted fixpoint component
# $_fix_<n>_<k>_<binder> written $_fix_N_<k>_<binder>.
fix_ids() {
  sed -E 's/\$_fix_[0-9]+_/$_fix_N_/g' "$@"
}

# Each line of stdin up to fresh identifiers: the lifted fixpoint components
# as fix_ids writes them, the other fresh identifiers as canonical_ids
# renumbers them on each line.
canonical() {
  fix_ids | canonical_ids line
}

# The bundle of <part> <declaration> has one axiom that is <name>: <formula>
# up to fresh identifiers, the lifted fixpoint components among them
# (canonical): <name> may be that of a lifted component, which
# require_bundle_axiom of the library would read as written.
require_fix_axiom() {
  local expected="$3: $4" count
  bundle "$1" "$2"
  count=$(canonical < "$out" | grep -cxF -- "$expected" || true)
  [ "$count" -eq 1 ] ||
    fail "$current (expected one axiom, up to fresh identifiers: $expected; found $count in:
$(canonical < "$out"))"
}

# The output or problem in $out mentions no fresh fixpoint symbol: no
# $_fix_ of a bundle, no '$_fix_ or c_24__fix__ of a problem.
forbid_fresh_fix() {
  ! grep -q '_fix_' "$out" ||
    fail "$current (a fresh fixpoint symbol: $(grep -m1 '_fix_' "$out"))"
}

# The successor equation of the component <c> of a block over nat is
# c(S(x)) = s(x), with no fresh fixpoint symbol in its bundle.
require_successor_names() {
  local c=$m.$1 s=$m.$2
  require_fix_axiom on "$1" "\$_def_$c\$S" "![$x : \$Any]: ((($c @ ($S @ $x)) = ($s @ $x)))"
  forbid_fresh_fix
}

# The bundles of <declaration> in the parts <a> and <b> are equal up to
# fresh identifiers.
require_same_bundle() {
  local decl=$1 a=$2 b=$3 part
  for part in "$a" "$b"; do
    bundle "$part" "$decl"
    fix_ids "$out" > "$scratch/fix"
    lines_by_skeleton "$scratch/fix" > "$scratch/$part"
  done
  cmp -s "$scratch/$a" "$scratch/$b" ||
    fail "$decl (the bundles of $a and $b differ beyond fresh identifiers: $(diff "$scratch/$a" "$scratch/$b" | head -n 4))"
}

# Point $out at a dumped problem.
problem() {
  out=$dumps/$1
  current=$1
  [ -s "$out" ] || fail "$1 (not written)"
}

# The closures on-<declaration>.p and off-<declaration>.p, each dumped after
# Hammer_cleanup, are the same bytes.
require_same_closure() {
  problem "off-$1.p"
  problem "on-$1.p"
  cmp -s "$dumps/on-$1.p" "$dumps/off-$1.p" ||
    fail "$current (differs from off-$1.p: $(cmp "$dumps/on-$1.p" "$dumps/off-$1.p" 2>&1))"
}

# Every component of each block declared by Fixpoint ... with ... names the
# others by their constants.
require_successor_names even odd
require_successor_names odd even
require_successor_names r0 r1
require_successor_names r1 r2
require_successor_names r2 r0
require_successor_names M.me M.mo
require_successor_names M.mo M.me
require_successor_names ie io
require_successor_names io ie

# Different inductives: tsize over tree calls fsize over forest, and back.
require_fix_axiom on tsize "\$_def_$m.tsize\$node" \
  "![$x : \$Any]: (![$y : \$Any]: ((($m.tsize @ (($m.node @ $x) @ $y)) = ($S @ ($m.fsize @ $y)))))"
forbid_fresh_fix
require_fix_axiom on fsize "\$_def_$m.fsize\$fcons" \
  "![$x : \$Any]: (![$y : \$Any]: ((($m.fsize @ (($m.fcons @ $x) @ $y)) = ((Corelib.Init.Nat.add @ ($m.tsize @ $x)) @ ($m.fsize @ $y)))))"
forbid_fresh_fix

# A section variable: the sibling is applied to it.
require_fix_axiom on pe "\$_def_$m.pe\$S" \
  "![0_c : \$Any]: (![$x : \$Any]: (((($m.pe @ 0_c) @ ($S @ $x)) = (($m.po @ 0_c) @ $x))))"
forbid_fresh_fix
require_fix_axiom on po "\$_def_$m.po\$S" \
  "![0_c : \$Any]: (![$x : \$Any]: (((($m.po @ 0_c) @ ($S @ $x)) = (($m.pe @ 0_c) @ $x))))"
forbid_fresh_fix

# Parameters bound inside the block.
x2='var_1_$Anonymous_#1'
y2='var_2_$Anonymous_#2'
require_fix_axiom on le "\$_def_$m.le\$cons" \
  "![2_A : \$Any]: (![$x2 : \$Any]: (![$y2 : \$Any]: (((($m.le @ 2_A) @ ((($dt.cons @ 2_A) @ $x2) @ $y2)) = (($m.lo @ 2_A) @ $y2)))))"
forbid_fresh_fix
require_fix_axiom on lo "\$_def_$m.lo\$cons" \
  "![2_A : \$Any]: (![$x2 : \$Any]: (![$y2 : \$Any]: (((($m.lo @ 2_A) @ ((($dt.cons @ 2_A) @ $x2) @ $y2)) = (($m.le @ 2_A) @ $y2)))))"
forbid_fresh_fix

# With the switch unset, the other component is a fresh symbol with its
# equations in the bundle.
fix='$_fix_N_1_odd'
require_fix_axiom off even "\$_def_$m.even\$S" "![$x : \$Any]: ((($m.even @ ($S @ $x)) = ($fix @ $x)))"
require_fix_axiom off even "$fix\$O" "(($fix @ $O) = $dt.false)"
require_fix_axiom off even "$fix\$S" "![$x : \$Any]: ((($fix @ ($S @ $x)) = ($m.even @ $x)))"

# Set again after it was unset, in one process: the bundle is the one of the
# switch set.
require_same_bundle even on again

# A block written inside one definition, and a binder named like a constant
# of the module that is not its component, keep the fresh symbol, and their
# bundles do not depend on the switch.
fix='$_fix_N_1_b'
require_fix_axiom on man "\$_def_$m.man\$S" "![$x : \$Any]: ((($m.man @ ($S @ $x)) = ($fix @ $x)))"
require_fix_axiom on man "$fix\$S" "![$x : \$Any]: ((($fix @ ($S @ $x)) = ($m.man @ $x)))"
require_same_bundle man on off
fix='$_fix_N_1_odd'
require_fix_axiom on col "\$_def_$m.col\$S" "![$x : \$Any]: ((($m.col @ ($S @ $x)) = ($fix @ $x)))"
require_fix_axiom on col "$fix\$S" "![$x : \$Any]: ((($fix @ ($S @ $x)) = ($m.col @ $x)))"
require_same_bundle col on off

# Blocks that differ from the block of the binder's namesake only at
# primitive integers, primitive floats or primitive projections keep the
# fresh symbol, and their bundles do not depend on the switch.
for pair in pcol:od fcol:fo; do
  c=${pair%:*}
  fix="\$_fix_N_1_${pair#*:}"
  require_fix_axiom on "$c" "\$_def_$m.$c\$S" "![$x : \$Any]: ((($m.$c @ ($S @ $x)) = ($fix @ $x)))"
  require_fix_axiom on "$c" "$fix\$S" "![$x : \$Any]: ((($fix @ ($S @ $x)) = ($m.$c @ $x)))"
  require_same_bundle "$c" on off
done
fix='$_fix_N_1_jo'
require_fix_axiom on jcol "\$_def_$m.jcol\$S" \
  "![2_r : \$Any]: (![$x : \$Any]: (((($m.jcol @ 2_r) @ ($S @ $x)) = (($fix @ 2_r) @ $x))))"
require_fix_axiom on jcol "$fix\$S" \
  "![2_r : \$Any]: (![$x : \$Any]: (((($fix @ 2_r) @ ($S @ $x)) = (($m.jcol @ 2_r) @ $x))))"
require_same_bundle jcol on off

# A candidate whose type cannot be encoded is rejected.
fix='$_fix_N_1_sod'
require_fix_axiom on sev "\$_def_$m.sev\$S" "![$x : \$Any]: ((($m.sev @ ($S @ $x)) = ($fix @ $x)))"
require_fix_axiom on sev "$fix\$S" "![$x : \$Any]: ((($fix @ ($S @ $x)) = ($m.sev @ $x)))"
require_same_bundle sev on off

# A block of cofixpoints names its components like a block of fixpoints;
# with the switch unset, the other component is a fresh symbol.
require_fix_axiom on zs "\$_def_$m.zs" "($m.zs = (($m.scons @ $O) @ $m.os))"
forbid_fresh_fix
require_fix_axiom on os "\$_def_$m.os" "($m.os = (($m.scons @ ($S @ $O)) @ $m.zs))"
forbid_fresh_fix
fix='$_fix_N_1_os'
require_fix_axiom off zs "\$_def_$m.zs" "($m.zs = (($m.scons @ $O) @ $fix))"
require_fix_axiom off zs "$fix" "($fix = (($m.scons @ ($S @ $O)) @ $m.zs))"

# A component whose type is a proposition is not named: fz keeps the fresh
# symbol for gz, and neither bundle depends on the switch.
bundle on fz
require_line "$current fresh symbol of gz" '$_fix_'
! grep -qF "$m.gz" "$out" || fail "$current (names $m.gz)"
require_same_bundle fz on off
require_same_bundle gz on off

# Delivery: a problem holding one component holds the equations and the
# typing of all the others, and the theory of the inductives they inspect.
problem on-even.p
for c in even odd; do
  for a in "\$_def_$m.$c\$O" "\$_def_$m.$c\$S" "\$_typeof_$m.$c" "\$_typeof_$m.$c\$applied"; do
    require_fof_axiom "$current" "$a"
  done
done
forbid_fresh_fix
problem on-r0.p
for c in r0 r1 r2; do
  for a in "\$_def_$m.$c\$O" "\$_def_$m.$c\$S" "\$_typeof_$m.$c" "\$_typeof_$m.$c\$applied"; do
    require_fof_axiom "$current" "$a"
  done
done
forbid_fresh_fix
problem on-tsize.p
for a in "\$_def_$m.fsize\$fnil" "\$_def_$m.fsize\$fcons" "\$_typeof_$m.fsize" \
         "\$_typeof_$m.fsize\$applied" "\$_inversion_$m.forest" "\$_typeof_$m.forest" \
         "\$_discrim_$m.fnil\$$m.fcons" "\$_inj_$m.fcons"; do
  require_fof_axiom "$current" "$a"
done
forbid_fresh_fix
problem on-zs.p
require_fof_axiom "$current" "\$_def_$m.os"
require_fof_axiom "$current" "\$_typeof_$m.os"
problem off-even.p
forbid_fof_axiom "$current" "\$_def_$m.odd\$S"
forbid_fof_axiom "$current" "\$_typeof_$m.odd"
problem on-fz.p
forbid_fof_axiom "$current" "\$_def_$m.gz"

# The closures of a declaration that is no block (Nat.add), of the blocks
# whose candidates are rejected and of fz do not depend on the switch, byte
# for byte: a lookup that rejects or finds no block mints nothing.
for d in add man col pcol fcol jcol sev fz; do
  require_same_closure "$d"
done

# Minimization: the core names the equation of odd alone, so odd alone is
# selected, and the problem holds the bundle of even too; with the switch
# unset, the bundle of odd alone.
problem min-odd.p
for c in even odd; do
  require_fof_axiom "$current" "\$_def_$m.$c\$O"
  require_fof_axiom "$current" "\$_def_$m.$c\$S"
done
forbid_fresh_fix
problem min-odd-off.p
require_fof_axiom "$current" "\$_def_$m.odd\$S"
forbid_fof_axiom "$current" "\$_def_$m.even\$S"
grep -q "^fof('\\\$_fix_[0-9]*_0_even\\\$S', axiom, " "$out" ||
  fail "$current (no fresh symbol of even)"

# The decision log has a line for every block of at least two components
# that is the value of a translated definition, whatever the switch: its
# components, those that are constants and the others.  oe is the first
# declaration of the part "off" with a line, so the lines before its first
# one are of the switch set; oe and oman are translated in that part alone.
log=$dumps/decisions.log
[ -s "$log" ] || fail "decisions.log (not written)"

# The line of the block of <declaration> with <components>, <with> and
# <without>.
block_line() {
  printf 'mutual_block\t%s.%s\tcomponents=%s\twith=%s\twithout=%s' \
    "$m" "$1" "$2" "$3" "$4"
}

# The file <file> of decision lines has the line of block_line <args>.
require_block_line() {
  local file=$1 expected
  shift
  expected=$(block_line "$@")
  grep -qxF -- "$expected" "$file" ||
    fail "$(basename "$file") (no decision line: $expected; found:
$(grep '^mutual_block' "$file"))"
}

require_block_line "$log" oe 2 2 0
require_block_line "$log" oman 2 1 1
awk -v stop="$(printf 'mutual_block\t%s.oe\t' "$m")" \
  'index($0, stop) == 1 { exit } { print }' "$log" > "$scratch/log-on"
require_block_line "$scratch/log-on" even 2 2 0
require_block_line "$scratch/log-on" man 2 1 1
require_block_line "$scratch/log-on" r0 3 3 0

# A block that only the definition of a premise mentions has its line from
# the problem that holds it.
problem min-par.p
require_fof_axiom "$current" "\$_def_$m.par"
require_fof_axiom "$current" "\$_def_$m.od3\$S"
require_block_line "$log" od3 2 2 0

echo "mutual fixpoints translation assertions passed"
