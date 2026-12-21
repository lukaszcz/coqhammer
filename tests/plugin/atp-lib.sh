# The ATPs the plugin tests run on dumped problems, and how they are invoked:
# shared by check-consistency.sh and transl-meaning-lib.sh.  POSIX sh.
#
#   atp_detect               set have_eprover, have_vampire, have_z3, have_cvc4
#                            (0 or 1) and have_timeout, printing a SKIP line for
#                            each prover not found; uses $tmpdir for a probe
#   atp_invoke P FILE T OUT  run prover P (E, Vampire, Z3 or CVC4) on FILE for T
#                            seconds, its output to OUT; returns its exit status
#                            and sets atp_wall_limit to the bound an external
#                            `timeout` enforced, or to empty
#   atp_parse_error OUT      whether the prover rejected the problem's syntax
#   atp_proved P OUT         whether P proved the conjecture
#   atp_countersat OUT       whether the prover found the conjecture does not
#                            follow (or the problem satisfiable)

atp_detect() {
  have_eprover=0
  have_vampire=0
  have_z3=0
  have_cvc4=0
  z3_bin=
  z3_style=

  if command -v eprover >/dev/null 2>&1; then
    have_eprover=1
  else
    echo "SKIP: eprover not found; skipping E checks"
  fi
  if command -v vampire >/dev/null 2>&1; then
    have_vampire=1
  else
    echo "SKIP: vampire not found; skipping Vampire checks"
  fi

  z3_detect_problem=$tmpdir/z3-detect.p
  printf '%s\n' 'fof(coqhammer_z3_detect, conjecture, $true).' >"$z3_detect_problem"
  if command -v z3_tptp >/dev/null 2>&1 &&
     z3_tptp -c -t:1 -file:"$z3_detect_problem" >/dev/null 2>&1; then
    have_z3=1
    z3_bin=z3_tptp
    z3_style=z3_tptp
  elif command -v z3 >/dev/null 2>&1 &&
       z3 -tptp -t:1000 "$z3_detect_problem" >/dev/null 2>&1; then
    have_z3=1
    z3_bin=z3
    z3_style=z3
  else
    echo "SKIP: z3 with TPTP support not found; skipping Z3 checks"
  fi

  if command -v cvc4 >/dev/null 2>&1; then
    have_cvc4=1
  else
    echo "SKIP: cvc4 not found; skipping CVC4 checks"
  fi

  if command -v timeout >/dev/null 2>&1; then
    have_timeout=1
  else
    have_timeout=0
    echo "SKIP: timeout not found; CVC4 is bounded only by its own --tlimit" >&2
  fi
}

# CVC4 does not reliably honour its own --tlimit on these problems: it can run
# for minutes past the limit inside quantifier instantiation, so the external
# wrapper is the real bound.  Kill it outright rather than with the wrapper's
# default SIGTERM, whose handler in CVC4 exits through abort(): that leaves a
# core file behind for every check and makes `timeout` announce the core dump
# in the captured output.  The wrapper fires a second beyond --tlimit, so only
# when --tlimit did not.
atp_invoke() {
  atp_wall_limit=
  case "$1" in
    E)
      eprover -s --cpu-limit="$3" --auto-schedule -R --print-statistics -p --tstp-format "$2" >"$4" 2>&1 ;;
    Vampire)
      vampire --mode casc -t "$3" --proof tptp --output_axiom_names on "$2" >"$4" 2>&1 ;;
    Z3)
      if [ "$z3_style" = z3_tptp ]; then
        "$z3_bin" -c -t:"$3" -file:"$2" >"$4" 2>&1
      else
        "$z3_bin" -tptp -t:$(($3 * 1000)) "$2" >"$4" 2>&1
      fi ;;
    CVC4)
      if [ "$have_timeout" -eq 1 ]; then
        atp_wall_limit=$(($3 + 1))
        timeout -s KILL "$atp_wall_limit" cvc4 --tlimit "$(($3 * 1000))" "$2" >"$4" 2>&1
      else
        cvc4 --tlimit "$(($3 * 1000))" "$2" >"$4" 2>&1
      fi ;;
    *)
      echo "unknown ATP $1" >&2
      return 2 ;;
  esac
}

atp_parse_error() {
  grep -Eiq '(syntax|parse|parser)[[:space:]_-]*error' "$1"
}

# E and Vampire say Theorem; ContradictoryAxioms proves nothing about the
# conjecture.
atp_proved() {
  case "$1" in
    E|Vampire) grep -Eq 'SZS status Theorem' "$2" ;;
    *) grep -Eq 'SZS status (Theorem|Unsatisfiable)|^unsat$' "$2" ;;
  esac
}

atp_countersat() {
  grep -Eq 'SZS status (CounterSatisfiable|Satisfiable)|^sat$' "$1"
}
