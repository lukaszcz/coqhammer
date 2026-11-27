# shellcheck shell=sh
# The command lines of E and Vampire and the reading of the answers of the
# provers, shared by the checkers that run them.  It is POSIX sh, so that both
# sh and Bash checkers source it; the shape assertions of
# transl-assert-lib.sh need no prover and are kept apart from it.
#
# Sourcing scripts must define fail, which reports its arguments and exits.

# Whether `timeout` is installed, which bounds the wall-clock time of a
# prover: 1 or 0.
if command -v timeout >/dev/null 2>&1; then
  atp_have_timeout=1
else
  atp_have_timeout=0
fi

# Runs <command> with its arguments, a prover given <seconds> of time by its
# own limit, killed by `timeout` after twice that of wall-clock time, so that
# a prover that hangs past its limit cannot block the checker.  Sets
# atp_wall_limit to that bound, or to the empty string when `timeout` is not
# installed and the prover is bounded by its own limit alone.  Returns the
# exit status of the prover, or 124, the status of `timeout`, when it killed
# the prover: its output then holds no answer.
atp_bounded() {
  atp_seconds=$1
  shift
  if [ "$atp_have_timeout" -eq 1 ]; then
    atp_wall_limit=$((atp_seconds * 2))
    timeout "$atp_wall_limit" "$@"
  else
    atp_wall_limit=
    "$@"
  fi
}

# Runs E on the problem <problem> for <seconds> of CPU time, with its output
# and errors in <out>, under atp_bounded, and returns its status.
run_eprover_on() {
  atp_bounded "$2" eprover -s --cpu-limit="$2" --auto-schedule -R --print-statistics \
    -p --tstp-format "$1" >"$3" 2>&1
}

# Runs Vampire on the problem <problem> for <seconds>, with its output and
# errors in <out>, under atp_bounded, and returns its status.
run_vampire_on() {
  atp_bounded "$2" vampire --mode casc -t "$2" --proof tptp --output_axiom_names on \
    "$1" >"$3" 2>&1
}

# The answer in the prover output <out>: "proof" for a proof of the
# conjecture or a refutation of the axioms, "countermodel" for a model of the
# axioms and the negated conjecture, else "no proof (<status>)" with the first
# SZS status given, or "no answer".  An SZS status line and, from Z3 and CVC4,
# a bare "unsat" or "sat" line are read.
atp_answer() {
  if grep -Eq 'SZS status (Theorem|Unsatisfiable|ContradictoryAxioms)|^unsat$' "$1"; then
    echo proof
  elif grep -Eq 'SZS status (CounterSatisfiable|Satisfiable)|^sat$' "$1"; then
    echo countermodel
  else
    atp_status=$(sed -nE 's/.*SZS status ([A-Za-z]+).*/\1/p' "$1" | head -n 1)
    if [ -n "$atp_status" ]; then
      echo "no proof ($atp_status)"
    else
      echo "no answer"
    fi
  fi
}

# Fails unless the problem <problem> has exactly one conjecture.
require_one_conjecture() {
  [ -f "$1" ] || fail "missing dumped problem $1"
  atp_conjectures=$(grep -Ec '^fof\(.*,[[:space:]]*conjecture,[[:space:]]*' "$1" || true)
  [ "$atp_conjectures" -eq 1 ] ||
    fail "expected exactly one conjecture in $1, found $atp_conjectures"
}

# Writes to <variant> the problem <problem> with its conjecture replaced by
# $false, so that a proof of the variant is a refutation of the axioms of
# <problem> alone.
# shellcheck disable=SC2016
write_false_variant() {
  require_one_conjecture "$1"
  sed 's/^fof(.*,[[:space:]]*conjecture,[[:space:]]*.*$/fof(goal, conjecture, $false)./' \
    "$1" >"$2"
}
