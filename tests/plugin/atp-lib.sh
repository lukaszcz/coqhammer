# shellcheck shell=sh
# The command lines of E and Vampire and the reading of the answers of the
# provers, shared by the checkers that run them.  It is POSIX sh, so that both
# sh and Bash checkers source it; the shape assertions of
# transl-assert-lib.sh need no prover and are kept apart from it.
#
# Sourcing scripts must define fail, which reports its arguments and exits.

# Runs E on the problem <problem> for <seconds> of CPU time, with its output
# and errors in <out>, and returns the exit status of E.
run_eprover_on() {
  eprover -s --cpu-limit="$2" --auto-schedule -R --print-statistics -p --tstp-format \
    "$1" >"$3" 2>&1
}

# Runs Vampire on the problem <problem> for <seconds>, with its output and
# errors in <out>, and returns the exit status of Vampire.
run_vampire_on() {
  vampire --mode casc -t "$2" --proof tptp --output_axiom_names on "$1" >"$3" 2>&1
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
