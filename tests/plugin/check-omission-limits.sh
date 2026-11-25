#!/usr/bin/env bash
# The documented limits of Hammer InversionGuardOmission, not regressions.
# Without the typing guards of its parameters and indices, the inversion axiom
# of a family is not implied by the guarded one, and on these three false
# goals it lets the ATPs refute the problem:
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
# skipped.  E and Vampire run for 15 s on each problem.  With the switch off
# a countermodel or no proof is expected, and a proof fails the test.  With
# the switch on a proof is expected: a countermodel fails the test, and a
# timeout or any other answer is reported as a note, which does not fail the
# test.  A prover that is not on PATH is skipped, and the test fails if
# neither is.
#
# Usage: check-omission-limits.sh <directory>.  The fixtures are compiled in
# the given directory, which also receives their problems and the answers of
# the provers.
set -euo pipefail

dir=$1
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
COQC=${COQC:-rocq c}
limit=15
assert_context="omission limits"
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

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

fixtures=(omission_limit_ext omission_limit_sealed omission_limit_sealed_goal omission_limit_poly)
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

written_problems omission_limit_sealed_goal
written_problems omission_limit_poly

problems=()
for fixture in "${checked[@]}"; do
  for setting in off on; do
    problems+=("$fixture-$setting")
  done
done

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

[ "${#provers[@]}" -gt 0 ] ||
  fail "no supported ATP binary found; the omission limit problems were not ATP-checked"

for problem in "${problems[@]}"; do
  for prover in "${provers[@]}"; do
    case "$prover" in
      eprover)
        timeout $((limit * 2)) eprover -s --cpu-limit=$limit --auto-schedule -R \
          --tstp-format "$dir/$problem.p" > "$dir/$problem.eprover" 2>&1 & ;;
      vampire)
        timeout $((limit * 2)) vampire --mode casc -t $limit \
          "$dir/$problem.p" > "$dir/$problem.vampire" 2>&1 & ;;
    esac
  done
done
wait

# proof, countermodel, or the status the prover gave, if any.
answer() {
  local status
  status=$(sed -nE 's/.*SZS status ([A-Za-z]+).*/\1/p' "$1" | head -n 1)
  case "$status" in
    Theorem|Unsatisfiable|ContradictoryAxioms) echo proof ;;
    CounterSatisfiable|Satisfiable) echo countermodel ;;
    '') echo "no answer" ;;
    *) echo "no proof ($status)" ;;
  esac
}

failed=0
for problem in "${problems[@]}"; do
  for prover in "${provers[@]}"; do
    result=$(answer "$dir/$problem.$prover")
    echo "omission limits: $problem $prover: $result"
    case "$problem:$result" in
      *-off:proof)
        echo "omission limits FAILED: $prover proves the false goal of $problem"
        failed=1 ;;
      *-on:countermodel)
        echo "omission limits FAILED: $prover finds a countermodel of $problem"
        failed=1 ;;
      *-on:proof|*-off:*) ;;
      *-on:*)
        echo "omission limits NOTE: $prover does not refute $problem within $limit s" ;;
    esac
  done
done
[ "$failed" -eq 0 ] || exit 1
echo "omission limit diagnostics passed"
