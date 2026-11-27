#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Prover-backed checks of Hammer IndexTerms on the problems index_terms_atp.v
# dumps: the introduction of a constructor at its index as written, and the
# elimination of a family at its exposed index.
#
#   intro-good.p      the goal Good (1 + k), cut down to the typing of k, the
#                     constructor statement of good and the conjecture;
#   min-intro-good.p  the problem hammer_replay_min writes for the core
#                     cores/index-good.out, which cites good alone;
#   elim-good.p       the goal exists k, n = S k under h : Good n, cut down
#                     to h, the inversion axiom of Good and the conjecture;
#   elim-sum.p        the goal exists n m, i = S (n + m) under h : Sum i, cut
#                     down to h, the inversion axiom of Sum and the
#                     conjecture.
#
# E and Vampire run for 15 s on each problem and must prove it, and on its
# variant whose conjecture is $false, asked as a refutation question of
# atp-lib.sh, which they must not prove and one of them at least must search.
# A prover that is not on PATH is skipped, and the test fails if neither is.
#
# Usage: check-index-terms-atp.sh <directory>.  The fixture is compiled in the
# given directory, which also receives its problems and the answers of the
# provers.
set -euo pipefail

dir=$1
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
COQC=${COQC:-rocq c}
limit=15
assert_context="index terms ATP"
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"
# shellcheck source=tests/plugin/atp-lib.sh
. "$here/atp-lib.sh"

mkdir -p "$dir/cores" "$dir/atp"
cp "$here/index_terms_atp.v" "$dir/"
cp "$here/cores/index-good.out" "$dir/cores/"
(cd "$dir" &&
   COQHAMMER_DUMP_DIR="$dir" $COQC index_terms_atp.v > index_terms_atp.log 2>&1) || {
  cat "$dir/index_terms_atp.log"
  fail "index_terms_atp.v does not compile"
}

dt=cCorelib_2eInit_2eDatatypes_2e
good=cindex__terms__atp_2eGood___24a1
add=cCorelib_2eInit_2eNat_2eadd___24a2

# Writes to <cut> the records of the problem <problem> named <name>..., which
# must all be there, and its conjecture.
cut_problem() {
  local problem=$1 cut=$2 name
  shift 2
  require_one_conjecture "$problem"
  : > "$cut"
  for name in "$@"; do
    grep -F "fof('$name', axiom, " "$problem" >> "$cut" ||
      fail "$problem has no axiom $name"
  done
  grep -E '^fof\(.*,[[:space:]]*conjecture,' "$problem" >> "$cut"
}

# The problem <problem> has a line matching the extended regular expression
# <regex>, labelled <label> in a failure.
require_problem_match() {
  grep -Eq -- "$3" "$1" || fail "$2 ($1 has no line matching: $3)"
}

provers=0
# Each installed prover proves the problem <problem> and does not refute the
# axioms of its variant whose conjecture is $false, asked as a refutation
# question of atp-lib.sh, which one of them at least must search.
assert_proved() {
  local problem=$1 name false answer search prover ran=0 searched=0
  name=$(basename "$problem" .p)
  false=$dir/atp/$name-false
  write_false_variant "$problem" "$false.p"
  for prover in eprover vampire; do
    command -v "$prover" >/dev/null 2>&1 || continue
    provers=$((provers + 1))
    ran=1
    "run_${prover}_on" "$problem" "$limit" "$dir/atp/$name-$prover.out" || true
    "run_${prover}_refutation_on" "$false.p" "$limit" "$false-$prover.out" || true
    answer=$(atp_answer "$dir/atp/$name-$prover.out")
    [ "$answer" = proof ] || fail "$prover on $name.p: $answer"
    answer=$(atp_answer "$false-$prover.out")
    [ "$answer" != proof ] || fail "$prover refutes the axioms of $name.p"
    search=$(atp_search "$false-$prover.out" "$limit")
    if [ "$search" = searched ]; then
      searched=1
      echo "index terms ATP: $prover proves $name.p and does not refute its axioms"
    else
      echo "index terms ATP: $prover proves $name.p; its axioms are $search"
    fi
  done
  [ "$ran" -eq 0 ] || [ "$searched" -eq 1 ] ||
    fail "no installed prover searched the axioms of $name.p"
}

# The introduction is at the index as written, 1 + k, in the dump and in
# the minimized problem.
one_plus_k="$add\(${dt}S___24a1\(${dt}O\),V0__k\)"
intro_good="^fof\('index_terms_atp\.good', axiom, "
intro_good+="!\[V0__k\]:\(${dt}nat___24t\(V0__k\) => $good\($one_plus_k\)\)\)\.$"
require_problem_match "$dir/intro-good.p" "introduction of good" "$intro_good"
require_problem_match "$dir/min-intro-good.p" "minimized introduction of good" "$intro_good"
# The elimination is at the exposed indices, S k and S (n + m).
inversion="^fof\('\\\$_inversion_index_terms_atp"
require_problem_match "$dir/elim-good.p" "inversion of Good" \
  "$inversion\.Good', axiom, .* = ${dt}S___24a1\(Vvar__0__k__[0-9]+\)\)\)\)\)\.$"
n_plus_m="$add\(Vvar__0__n__[0-9]+,Vvar__1__m__[0-9]+\)"
require_problem_match "$dir/elim-sum.p" "inversion of Sum" \
  "$inversion\.Sum', axiom, .* = ${dt}S___24a1\($n_plus_m\)\)\)\)\)\)\.$"

cut_problem "$dir/intro-good.p" "$dir/atp/intro-good-cut.p" '$_typeof_k' 'index_terms_atp.good'
cut_problem "$dir/elim-good.p" "$dir/atp/elim-good-cut.p" h '$_inversion_index_terms_atp.Good'
cut_problem "$dir/elim-sum.p" "$dir/atp/elim-sum-cut.p" h '$_inversion_index_terms_atp.Sum'
for problem in intro-good-cut min-intro-good elim-good-cut elim-sum-cut; do
  case "$problem" in
    min-intro-good) assert_proved "$dir/$problem.p" ;;
    *) assert_proved "$dir/atp/$problem.p" ;;
  esac
done
[ "$provers" -gt 0 ] || fail "neither eprover nor vampire is installed"
echo "index terms ATP assertions passed"
