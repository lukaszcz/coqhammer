#!/usr/bin/env bash
# The documented limits of Hammer InversionGuardOmission, not regressions.
# Without the typing guards of its parameters and indices, the inversion axiom
# of a family is not implied by the guarded one, and with the switch on the
# axioms of the problem of each of these three false goals are by themselves
# contradictory, so that the ATPs prove any conjecture from them:
#
#   omission_limit_ext.v          an index of a sealed type, with functional
#                                 and propositional extensionality;
#   omission_limit_sealed_goal.v  an index of a sealed primitive record whose
#                                 only field the translation erases, over the
#                                 definitions of omission_limit_sealed.v;
#   omission_limit_poly.v         the same at a polymorphic predicate.
#
# Each fixture translates its false goal with the switch off and on.  The two
# problems of a fixture must differ, and only in lines of $_inversion_ axioms
# up to fresh identifiers.  omission_limit_ext.v writes its problems with
# hammer_dump, which needs no prover; the other two fixtures with hammer,
# which writes no problem when it finds no ATP, and their checks are then
# skipped.
#
# E and Vampire then run for 15 s on the variant of each problem whose
# conjecture is $false, asked as a refutation question of atp-lib.sh, and on
# the problem with the switch off.  With the switch on each prover must
# refute the axioms: any other answer fails the test.  With the switch off a
# prover that refutes the axioms or proves the false goal fails the test,
# and each of the two problems must be searched by one prover: an answer
# that is not that of a search checks nothing.  A prover that is not on PATH
# is skipped, and the test fails if neither is.
#
# Usage: check-omission-limits.sh <directory> [shapes].  The fixtures are
# compiled in the given directory, which also receives their problems and the
# answers of the provers.  With "shapes", only omission_limit_ext.v is
# compiled, and only the assertions on the text of its problems are made: no
# prover is run.
set -euo pipefail

dir=$1
mode=${2:-all}
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
COQC=${COQC:-rocq c}
limit=15
assert_context="omission limits"
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"
# shellcheck source=tests/plugin/atp-lib.sh
. "$here/atp-lib.sh"

case "$mode" in
  all) fixtures=(omission_limit_ext omission_limit_sealed omission_limit_sealed_goal omission_limit_poly) ;;
  shapes) fixtures=(omission_limit_ext) ;;
  *) fail "unknown mode $mode (expected all or shapes)" ;;
esac
for fixture in "${fixtures[@]}"; do
  cp "$here/$fixture.v" "$dir/"
done
mkdir -p "$dir/atp"
for fixture in "${fixtures[@]}"; do
  (cd "$dir" &&
     TMPDIR="$dir/atp" COQHAMMER_DUMP_DIR="$dir" $COQC "$fixture.v" > "$fixture.log" 2>&1) || {
    cat "$dir/$fixture.log"
    echo "omission limits: $fixture.v does not compile"
    exit 1
  }
done

checked=(omission_limit_ext)

# The problems a fixture wrote under TMPDIR, in the order of its hammer
# calls: the first with the switch off, the second with it on.  A fixture
# whose hammer found no ATP wrote none, and is skipped.
written_problems() {
  local fixture=$1
  local -a problems
  mapfile -t problems < <(
    sed -nE "s/.*Writing translated problem to file '([^']+)'.*/\1/p" "$dir/$fixture.log"
  )
  if [ "${#problems[@]}" -eq 0 ] &&
       ! grep -Eq '^(Eprover|Vampire|Z3|CVC4) found' "$dir/$fixture.log"; then
    echo "SKIP: hammer found no ATP; skipping the checks of $fixture.v, which writes no problem"
    return
  fi
  [ "${#problems[@]}" -eq 2 ] || {
    echo "omission limits: $fixture.v wrote ${#problems[@]} problems (expected 2)"
    exit 1
  }
  cp "${problems[0]}" "$dir/$fixture-off.p"
  cp "${problems[1]}" "$dir/$fixture-on.p"
  checked+=("$fixture")
}

if [ "$mode" = all ]; then
  written_problems omission_limit_sealed_goal
  written_problems omission_limit_poly
fi

# The lines of a problem, its $_inversion_ axioms left out, with its fresh
# identifiers renamed.
other_lines() {
  grep -Fv "fof('\$_inversion_" "$1" | canonical_ids file
}

# The names of the $_inversion_ axioms of a problem.
inversion_names() {
  sed -nE "s/^fof\('(\\\$_inversion_[^']*)', .*/\1/p" "$1" | sort
}

for fixture in "${checked[@]}"; do
  off=$dir/$fixture-off.p
  on=$dir/$fixture-on.p
  ! cmp -s "$off" "$on" ||
    fail "$fixture: the problems with the switch off and on are the same"
  [ "$(other_lines "$off")" = "$(other_lines "$on")" ] ||
    fail "$fixture: the problems with the switch off and on differ outside the \$_inversion_ axioms"
  [ "$(inversion_names "$off")" = "$(inversion_names "$on")" ] ||
    fail "$fixture: the problems with the switch off and on have different \$_inversion_ axioms"
  echo "omission limits: $fixture: the problems with the switch off and on differ only in their \$_inversion_ axioms"
done

if [ "$mode" = shapes ]; then
  echo "omission limit shape assertions passed"
  exit 0
fi

provers=()
if command -v eprover >/dev/null 2>&1; then
  provers+=(eprover)
else
  echo "SKIP: eprover not found; skipping E omission limit checks"
fi
if command -v vampire >/dev/null 2>&1; then
  provers+=(vampire)
else
  echo "SKIP: vampire not found; skipping Vampire omission limit checks"
fi
[ "${#provers[@]}" -gt 0 ] ||
  fail "no supported ATP binary found; the omission limit problems were not ATP-checked"

problems=()
for fixture in "${checked[@]}"; do
  for setting in off on; do
    write_false_variant "$dir/$fixture-$setting.p" "$dir/$fixture-$setting-false.p"
  done
  problems+=("$fixture-off" "$fixture-off-false" "$fixture-on-false")
done

for problem in "${problems[@]}"; do
  for prover in "${provers[@]}"; do
    case "$problem" in
      *-false) runner=run_${prover}_refutation_on ;;
      *) runner=run_${prover}_on ;;
    esac
    "$runner" "$dir/$problem.p" "$limit" "$dir/$problem.$prover" &
  done
done
wait

failed=0
for problem in "${problems[@]}"; do
  searched=0
  for prover in "${provers[@]}"; do
    result=$(atp_answer "$dir/$problem.$prover")
    search=$(atp_search "$dir/$problem.$prover" "$limit")
    echo "omission limits: $problem $prover: $result, $search"
    [ "$search" != searched ] || searched=1
    case "$problem:$result" in
      *-off:proof)
        echo "omission limits FAILED: $prover proves the false goal of $problem"
        failed=1 ;;
      *-off-false:proof)
        echo "omission limits FAILED: $prover refutes the axioms of $problem"
        failed=1 ;;
      *-on-false:proof|*-off:*|*-off-false:*) ;;
      *-on-false:*)
        echo "omission limits FAILED: $prover does not refute the axioms of $problem ($result)"
        failed=1 ;;
    esac
  done
  case "$problem" in
    *-off|*-off-false)
      if [ "$searched" -eq 0 ]; then
        echo "omission limits FAILED: no installed prover searched $problem"
        failed=1
      fi ;;
  esac
done
[ "$failed" -eq 0 ] || exit 1
echo "omission limit diagnostics passed"
