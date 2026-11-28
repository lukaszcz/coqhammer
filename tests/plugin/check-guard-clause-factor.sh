#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks of the clause factor of expanded guards on guard_clause_factor.v,
# which it compiles in the directory $1 with COQHAMMER_DUMP_DIR and
# COQHAMMER_STAGE_R_LOG set, and again with the dumps in $1/unwritable and
# the log in a directory that does not exist.  Its output is split at the
# lines "guard_clause_factor: <part> <declaration>": the part "default" is
# translated with every option at its default, the part "xlfirst" with the
# guard of xl translated first, the part "off" with Hammer MembershipBridge
# unset, and the part "pinned", which is compared with
# guard_clause_factor.expected, after a Hammer_cleanup with every option at
# its default.
#
# The shape assertions need no prover.  Then E counts the clauses of the
# applied typing of Ascii with the bridge on and off, and E and Vampire run
# for 15 s on the problems the file dumps:
#
#   five-goal.p, mixed-goal.p  the goals stated as five_all and pw_mixed,
#                              which are among their premises;
#   ascii-canary.p             the goal Q ascii (Ascii true false ...) under
#                              q_all;
#   ascii-cut.p                that problem cut down to q_all, the typing of
#                              ascii, the applied typing of Ascii, the bridge
#                              of bool, the definitions the writer adds for
#                              them and the conjecture, which only the bridge
#                              of bool relates;
#   ascii-cut-unbridged.p      the cut problem without the bridge.
#
# Each prover must prove ascii-cut.p and must not prove
# ascii-cut-unbridged.p, and it must not refute the axioms of five-goal.p,
# mixed-goal.p and ascii-canary.p, asked as refutation questions of
# atp-lib.sh, which one of them at least must search.  A prover that is not
# on PATH is skipped, and the test fails if neither is.
#
# Usage: check-guard-clause-factor.sh <directory>.
set -euo pipefail

dir=$1
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
COQC=${COQC:-rocq c}
limit=15
all=$dir/guard_clause_factor.out
log=$dir/decision.log
assert_context=guard_clause_factor
bundle_marker='guard_clause_factor: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"
# shellcheck source=tests/plugin/atp-lib.sh
. "$here/atp-lib.sh"

make_scratch_dir
mkdir -p "$dir/atp"
cp "$here/guard_clause_factor.v" "$dir/"
: > "$log"
mkdir -p "$dir/unwritable"
(cd "$dir" &&
   COQHAMMER_DUMP_DIR="$dir" COQHAMMER_STAGE_R_LOG="$log" \
     $COQC guard_clause_factor.v > "$all" 2> "$dir/err") || {
  cat "$all" "$dir/err"
  fail "guard_clause_factor.v does not compile"
}
(cd "$dir" &&
   COQHAMMER_DUMP_DIR="$dir/unwritable" \
     COQHAMMER_STAGE_R_LOG="$dir/missing/log" \
     $COQC guard_clause_factor.v > "$dir/unwritable/out" \
       2> "$dir/unwritable/err") || {
  cat "$dir/unwritable/out" "$dir/unwritable/err"
  fail "guard_clause_factor.v does not compile with an unwritable decision log"
}

m=guard_clause_factor
dt=Corelib.Init.Datatypes
ascii_applied='$_typeof_Stdlib.Strings.Ascii.Ascii$applied'
bool_atom_text="@ $dt.bool)"
bool_tptp=cCorelib_2eInit_2eDatatypes_2ebool___24t
true_tptp=cCorelib_2eInit_2eDatatypes_2etrue

# Sets line to the axiom <name> of the bundle of <part> <declaration>, up to
# fresh identifiers.
read_axiom() {
  bundle "$1" "$2"
  read_unique_line "$current axiom $3" "$3: "
  line=$(printf '%s\n' "$unique_line" | canonical_ids line)
}

# The extended regular expression of the expanded guard of a variable, \1,
# at an enumeration of the two constructors <c1> and <c2> with the payloads
# <p1> and <p2>, all four regular expressions.
enum2_expansion() {
  printf '%s' '\(\(\| @ \(\(& @ \(([^ ()]+) = '"$1"'\)\) @ '"$2"'\)\) @ \(\(& @ \(\1 = '"$3"'\)\) @ '"$4"'\)\)'
}

# Each line of stdin with every guard of a variable that is the expansion
# <expansion>, an extended regular expression in which \1 is the variable,
# stated by its typing atom at <type> instead.
atomize() {
  sed -E 's/'"$2"'/(($HasType @ \1) @ '"$1"')/g'
}

bool_expansion=$(enum2_expansion "$dt\.true" '\$True' "$dt\.false" '\$True')
l_expansion=$(enum2_expansion "$m\.l0" '\$True' "$m\.l1" \
  "\\(Corelib\\.Init\\.Logic\\.inhabited @ $m\\.L\\)")

# The bundle of <part> <declaration> holds the bridge of bool, which is not
# the tautology of its typing atom.
require_bool_bridge() {
  bundle "$1" "$2"
  read_unique_line "$current bridge of bool" '$_member_'
  local bridge
  bridge=$(printf '%s\n' "$unique_line" | canonical_ids line)
  [ "$bridge" = '$_member_#1: ![var_#2 : $Any]: (((<=> @ (($HasType @ var_#2) @ '"$dt"'.bool)) @ ((| @ ((& @ (var_#2 = '"$dt"'.true)) @ $True)) @ ((& @ (var_#2 = '"$dt"'.false)) @ $True))))' ] ||
    fail "$current (not the bridge of bool: $unique_line)"
}

# The axiom <name> of <declaration> states its <n> bool guards of its leading
# prefix by typing atoms and is otherwise its translation with the bridge
# off, up to fresh identifiers, and its bundle holds the bridge of bool.
require_atoms() {
  local declaration=$1 name=$2 n=$3 off
  read_axiom off "$declaration" "$name"
  off=$line
  require_text_count_exact "off:$declaration $name" "$off" "$bool_atom_text" 0
  read_axiom default "$declaration" "$name"
  require_text_count_exact "$current $name" "$line" "$bool_atom_text" "$n"
  [ "$line" = "$(printf '%s\n' "$off" | atomize "$dt.bool" "$bool_expansion")" ] ||
    fail "$current $name (expected the translation with the bridge off with its bool guards as atoms; found: $line; off: $off)"
  require_bool_bridge default "$declaration"
}

# The axiom <name> of <declaration> is in <part> its translation with the
# bridge off, up to fresh identifiers: its guards keep their expansions.
require_expansions() {
  local part=$1 declaration=$2 name=$3 off
  read_axiom off "$declaration" "$name"
  off=$line
  read_axiom "$part" "$declaration" "$name"
  [ "$line" = "$off" ] ||
    fail "$current $name (expected its translation with the bridge off: $off; found: $line)"
}

# The applied typings of Ascii (8 bool arguments, 256 combinations) and of
# Quad (4, 16) state their argument guards by atoms; those of negb (2) and
# andb (4) keep their expansions, and so does the statement with three bool
# binders (8).  The statement with five (32) takes atoms, and so do the bool
# binders of pw_mixed (3 * 2 * 2), whose binder at pw A, an instance at a
# variable A : Prop, which gets no bridge, keeps its expansion.
require_atoms Ascii "$ascii_applied" 8
require_atoms Quad "\$_typeof_$m.Quad\$applied" 4
require_atoms five_all "$m.five_all" 5
require_atoms pw_mixed "$m.pw_mixed" 2
require_text "default:pw_mixed $m.pw_mixed" "$line" "= ($m.pw3 @ 0_A))) @ \$True)"
require_expansions default negb "\$_typeof_$dt.negb\$applied"
require_expansions default andb "\$_typeof_$dt.andb\$applied"
require_expansions default three_all "$m.three_all"

# The prefix runs through the premise of after_premise: its four bool
# binders (16) take atoms.  The subset binder of subset_mixed, which does not
# count, keeps its expansion while its four bool binders (16) take atoms.
require_atoms after_premise "$m.after_premise" 4
require_atoms subset_mixed "$m.subset_mixed" 4
require_text "default:subset_mixed $m.subset_mixed" "$line" \
  "((& @ ((\$HasType @ 0_s) @ $dt.nat)) @ ((Corelib.Init.Peano.lt @ 0_s) @"

# The binders inside a premise and under an existential are not in the
# prefix, and neither is anything of a statement that is a definition: the
# axiom five_def is the constant all_five, whose definition keeps the five
# expansions of its binders.
for declaration in inside_premise under_exists five_def; do
  require_expansions default "$declaration" "$m.$declaration"
done
require_expansions default all_five "\$_def_$m.all_five"
read_axiom default inside_premise "$m.inside_premise"
require_text_count_exact "$current $m.inside_premise" "$line" "= $dt.true)) @ \$True)" 5
read_axiom default under_exists "$m.under_exists"
require_text_count_exact "$current $m.under_exists" "$line" "= $dt.true)) @ \$True)" 4
read_axiom default five_def "$m.five_def"
[ "$line" = "$m.five_def: $m.all_five" ] ||
  fail "$current $m.five_def (expected the constant $m.all_five: $line)"
read_axiom default all_five "\$_def_$m.all_five"
require_text_count_exact "$current \$_def_$m.all_five" "$line" "= $dt.true)) @ \$True)" 5

# The guard at ie true is a disjunction over the three constructors of ie,
# the one of ie2 with the index equation true = false, so the two binders of
# ie_all count 9 and take atoms, with the bridge of ie true in the bundle.
read_axiom off ie_all "$m.ie_all"
for constructor in ie1 ie2 ie3; do
  require_text_count_exact "$current $m.ie_all" "$line" "= $m.$constructor))" 2
done
require_text_count_exact "$current $m.ie_all" "$line" "($dt.true = $dt.false)" 2
read_axiom default ie_all "$m.ie_all"
require_text_count_exact "$current $m.ie_all" "$line" "@ ($m.ie @ $dt.true))" 2
require_text_count_exact "$current $m.ie_all" "$line" "= $m.ie1))" 0
read_unique_line "$current bridge of ie true" '$_member_'
[ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = '$_member_#1: ![var_#2 : $Any]: (((<=> @ (($HasType @ var_#2) @ ('"$m"'.ie @ '"$dt"'.true))) @ ((| @ ((& @ (var_#2 = '"$m"'.ie1)) @ ('"$dt"'.true = '"$dt"'.true))) @ ((| @ ((& @ (var_#2 = '"$m"'.ie2)) @ ('"$dt"'.true = '"$dt"'.false))) @ ((& @ (var_#2 = '"$m"'.ie3)) @ ('"$dt"'.true = '"$dt"'.true))))))' ] ||
  fail "$current (not the bridge of ie true: $unique_line)"

# With the bridge off, the applied typing of Ascii keeps its eight expanded
# guards.
read_axiom off Ascii "$ascii_applied"
require_text_count_exact "$current $ascii_applied" "$line" "= $dt.true)) @ \$True)" 8

# The enumerations that get no bridge keep their expansions: an instance at
# a variable that is a proposition, a sumbool of two propositions, an
# instance whose parameter holds a cast, a let or a match on a proof, and a
# type definition.
for declaration in pw_all sb_all cast_all let_all case_all flag_all; do
  require_expansions default "$declaration" "$m.$declaration"
done

# L, a type that occurs as a term in its own payload, is on a cycle through
# its bridge and regular: l_all is its translation with the bridge off, where
# L is on no cycle and its four guards keep their expansions, with exactly
# those guards stated by typing atoms, and L gets no bridge, whether xl or
# l_all is translated first.
read_axiom off l_all "$m.l_all"
off=$line
require_text_count_exact "$current $m.l_all" "$off" '$HasType' 0
for part in default xlfirst; do
  read_axiom "$part" l_all "$m.l_all"
  [ "$line" = "$(printf '%s\n' "$off" | atomize "$m.L" "$l_expansion")" ] ||
    fail "$current $m.l_all (expected the translation with the bridge off with its L guards as atoms; found: $line; off: $off)"
  bundle "$part" l_all
  forbid_line "$current bridge of L" '$_member_'
done

# The decision log holds, each at least once, exactly the lines of the axioms
# that take atoms, with their products: the applied typings of Ascii and Quad
# and the statements five_all, pw_mixed, after_premise, subset_mixed and
# ie_all, and the applied typings of P5 and Pm, which the problems of the
# goals about them hold, and the line of the cycle of L.
expected_log=$(
  {
    printf 'atoms\t%s\t%s\n' \
      "$ascii_applied" 256 "\$_typeof_$m.Quad\$applied" 16 \
      "\$_typeof_$m.P5\$applied" 32 "\$_typeof_$m.Pm\$applied" 12 \
      "$m.five_all" 32 "$m.pw_mixed" 12 "$m.after_premise" 16 \
      "$m.subset_mixed" 16 "$m.ie_all" 9
    printf 'class\t%s\t[]\tcycle\n' "$m.L"
  } | LC_ALL=C sort)
found_log=$(LC_ALL=C sort -u "$log")
[ "$found_log" = "$expected_log" ] ||
  fail "decision log (expected the lines: $expected_log; found: $found_log)"

# The part "pinned", from its first line to the line "guard_clause_factor:
# end", is guard_clause_factor.expected byte for byte, fresh identifiers
# included: the translation of declarations none of whose prefixes exceeds the
# factor, which is the same whatever the factor.  The numbering is compared
# as it is, so that a computation made for the rule that consumed a fresh
# identifier in an axiom that takes no atom would show here.
expected=$here/guard_clause_factor.expected
awk -v start="${bundle_marker}pinned " -v stop="${bundle_marker}end" '
  index($0, stop) == 1 { inside = 0 }
  index($0, start) == 1 { inside = 1 }
  inside' "$all" > "$scratch/pinned"
diff -u "$expected" "$scratch/pinned" >&2 ||
  fail "part pinned (differs from $expected byte for byte)"

# With the decision log in a directory that does not exist, the output and
# the problems are the same, and one warning names the log.
cmp -s "$all" "$dir/unwritable/out" ||
  fail "the output with an unwritable decision log differs: $(
    diff "$all" "$dir/unwritable/out" | head -n 4)"
for problem in "$dir"/*.p; do
  cmp -s "$problem" "$dir/unwritable/$(basename "$problem")" ||
    fail "$(basename "$problem") differs with an unwritable decision log"
done
warnings=$(grep -Fc -- "$dir/missing/log" "$dir/unwritable/err" || true)
[ "$warnings" -eq 1 ] ||
  fail "an unwritable decision log (expected one warning naming it; found $warnings)"

# The record named <name> of the problem <problem>.
record() {
  grep -F "fof('$2', " "$1" || fail "$1 has no record $2"
}

# Fails unless the problem <problem> holds the bridge of bool, or has no bool
# typing atom outside the bridges and the definition of the atom.
require_bridge_for_atoms() {
  local problem=$1
  if grep -v -e "^fof('\\\$_member_" -e "^fof('\\\$tdef_" "$problem" | grep -Fq "$bool_tptp("; then
    grep -Eq "^fof\('\\\$_member_[0-9]+', axiom, !\[[^]]*\]:\($bool_tptp\(" "$problem" ||
      fail "$problem (a bool typing atom with no bridge of bool)"
  fi
}

# As a selected premise five_all takes atoms, and as the conjecture its
# statement keeps the expansions; the premise is the same in another problem
# and in the problem made again after the bridge was off, when it keeps its
# expansions.
premise=$(record "$dir/five-goal.p" "$m.five_all")
require_text_count_exact "five_all in five-goal.p" "$premise" "$bool_tptp(" 5
require_text_count_exact "five_all in five-goal.p" "$premise" "= $true_tptp)" 0
conjecture=$(grep -E "^fof\('_HAMMER_GOAL', conjecture, " "$dir/five-goal.p")
require_text_count_exact "conjecture of five-goal.p" "$conjecture" "$bool_tptp(" 0
require_text_count_exact "conjecture of five-goal.p" "$conjecture" "= $true_tptp)" 5
[ "$(record "$dir/five-other.p" "$m.five_all")" = "$premise" ] ||
  fail "five_all differs between five-goal.p and five-other.p"
cmp -s "$dir/five-goal.p" "$dir/five-on2.p" ||
  fail "five-goal.p and five-on2.p, made before and after the bridge was off, differ"
off_premise=$(record "$dir/five-off.p" "$m.five_all")
require_text_count_exact "five_all in five-off.p" "$off_premise" "$bool_tptp(" 0
require_text_count_exact "five_all in five-off.p" "$off_premise" "= $true_tptp)" 5
premise=$(record "$dir/mixed-goal.p" "$m.pw_mixed")
require_text_count_exact "pw_mixed in mixed-goal.p" "$premise" "$bool_tptp(" 2
for problem in "$dir"/*.p; do
  require_bridge_for_atoms "$problem"
done

# The clauses E's clausifier makes of the applied typing of Ascii: one
# clause, with one literal per argument, with the bridge on, against the
# clauses of the eight expanded guards with it off.
if command -v eprover >/dev/null 2>&1; then
  for part in on off; do
    record "$dir/ascii-$part.p" "$ascii_applied" > "$dir/atp/ascii-applied-$part.p"
    eprover --cnf --no-preprocessing "$dir/atp/ascii-applied-$part.p" \
      > "$dir/atp/ascii-applied-$part.cnf" 2>&1 || true
    clauses=$(grep -c '^cnf(' "$dir/atp/ascii-applied-$part.cnf" || true)
    echo "guard clause factor: $ascii_applied, bridge $part: $clauses clauses"
    eval "clauses_$part=\$clauses"
  done
  [ "$clauses_on" -eq 1 ] ||
    fail "$ascii_applied is $clauses_on clauses with the bridge on, not one"
  [ "$clauses_off" -gt 1 ] ||
    fail "$ascii_applied is $clauses_off clauses with the bridge off"
fi

# The canary holds q_all, the applied typing of Ascii with its argument
# guards as atoms, and the bridge of bool.
canary=$dir/ascii-canary.p
require_one_conjecture "$canary"
grep -Fxq "fof('q_all', axiom, ![V0__A]:(cType___24t(V0__A) => ![V1__a]:(t(V1__a, V0__A) => c${m//_/__}_2eQ___24a2(V0__A,V1__a))))." "$canary" ||
  fail "$canary lacks the statement of q_all"
require_text_count_exact "applied typing of Ascii in $canary" \
  "$(record "$canary" "$ascii_applied")" "$bool_tptp(" 8
bridge=$(grep -E "^fof\('\\\$_member_[0-9]+', axiom, !\[[^]]*\]:\($bool_tptp\(" "$canary") ||
  fail "$canary lacks the bridge of bool"
bridge_name=${bridge#fof(\'}
bridge_name=${bridge_name%%\'*}
cut=$dir/atp/ascii-cut.p
: > "$cut"
for name in q_all '$_typeof_Stdlib.Strings.Ascii.ascii' \
            '$tdef_Stdlib.Strings.Ascii.ascii' \
            '$adef_Stdlib.Strings.Ascii.Ascii_$a8' "$ascii_applied" \
            "$bridge_name" _HAMMER_COQ_TRUE; do
  record "$canary" "$name" >> "$cut"
done
grep -E '^fof\(.*,[[:space:]]*conjecture,' "$canary" >> "$cut"
grep -vF "fof('$bridge_name', " "$cut" > "$dir/atp/ascii-cut-unbridged.p"

provers=()
for prover in eprover vampire; do
  command -v "$prover" >/dev/null 2>&1 && provers+=("$prover")
done
[ "${#provers[@]}" -gt 0 ] || fail "neither eprover nor vampire is installed"
for prover in "${provers[@]}"; do
  for name in ascii-cut ascii-cut-unbridged; do
    "run_${prover}_on" "$dir/atp/$name.p" "$limit" "$dir/atp/$name-$prover.out" || true
  done
  answer=$(atp_answer "$dir/atp/ascii-cut-$prover.out")
  [ "$answer" = proof ] || fail "$prover on ascii-cut.p: $answer"
  answer=$(atp_answer "$dir/atp/ascii-cut-unbridged-$prover.out")
  [ "$answer" != proof ] || fail "$prover proves ascii-cut-unbridged.p"
  echo "guard clause factor: $prover proves ascii-cut.p; on ascii-cut-unbridged.p: $answer"
done
# The refutation questions run at once, each prover on each problem.
refuted=("$dir/five-goal.p" "$dir/mixed-goal.p" "$canary")
for problem in "${refuted[@]}"; do
  false=$dir/atp/$(basename "$problem" .p)-false
  write_false_variant "$problem" "$false.p"
  for prover in "${provers[@]}"; do
    "run_${prover}_refutation_on" "$false.p" "$limit" "$false-$prover.out" &
  done
done
wait
for problem in "${refuted[@]}"; do
  false=$dir/atp/$(basename "$problem" .p)-false
  searched=0
  for prover in "${provers[@]}"; do
    answer=$(atp_answer "$false-$prover.out")
    [ "$answer" != proof ] || fail "$prover refutes the axioms of $problem"
    search=$(atp_search "$false-$prover.out" "$limit")
    [ "$search" != searched ] || searched=1
    echo "guard clause factor: $prover does not refute the axioms of $(basename "$problem"); they are $search"
  done
  [ "$searched" -eq 1 ] || fail "no installed prover searched the axioms of $problem"
done
echo "guard clause factor assertions passed"
