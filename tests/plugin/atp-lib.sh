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

# A refutation question asks whether the axioms of a problem whose
# conjecture is $false are contradictory, and each prover is asked it in a
# form in which it searches the whole axiom set.

# Runs E on the refutation question <problem> for <seconds>, as
# run_eprover_on does, on the problem with every axiom given the role
# hypothesis, written to <out>.p.  The command line of the hammer prunes the
# axioms with SInE, which selects them from the symbols of the conjecture and
# the hypotheses: $false has none, so that E keeps no axiom of a large
# problem and gives up at once.  A hypothesis is assumed as an axiom is, and
# SInE keeps every one.
run_eprover_refutation_on() {
  sed -E "s/^fof\(('[^']*'|[^,']*),[[:space:]]*axiom,/fof(\1, hypothesis,/" \
    "$1" >"$3.p"
  run_eprover_on "$3.p" "$2" "$3"
}

# Runs Vampire on the refutation question <problem> for <seconds>: its
# command line searches the whole axiom set as it is.
run_vampire_refutation_on() {
  run_vampire_on "$@"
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

# Whether the prover output <out>, of a run for <seconds> on a problem it
# was to find no proof of, comes from a search: "searched", or "not searched
# (<reason>)", which checks nothing.  A prover that answered nothing -- killed
# at the wall-clock limit, crashed -- did not search.  E reports GaveUp, with
# the exit status 9, both when its schedule runs to the end of the limit
# without a proof, a search, and when it ends within a fraction of a second
# because the strategies it chose had nothing to search: its selection pruned
# every axiom, or an incomplete strategy ran out of clauses.  The user time E
# reports tells the two apart: under half the limit, E did not search.
atp_search() {
  atp_found=$(atp_answer "$1")
  case "$atp_found" in
    "no answer")
      echo "not searched (no answer)"
      return ;;
    "no proof (GaveUp)")
      atp_user=$(sed -nE 's/^% User time[[:space:]]*:[[:space:]]*([0-9.]+) s.*/\1/p' "$1" |
        tail -n 1)
      if [ -n "$atp_user" ] &&
         awk -v u="$atp_user" -v l="$2" 'BEGIN { exit !(u < l / 2) }'; then
        echo "not searched (gave up after $atp_user s)"
        return
      fi ;;
  esac
  echo searched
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
