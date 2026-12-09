#!/bin/sh
# Compiles the canary sources consistency_canaries.v, pattern_rule_canaries.v,
# local_fact_canaries.v, applied_typing_defs.v and applied_typing_canaries.v
# in this directory, with their problems dumped to a temporary directory,
# checks that each problem holds the formulas its canary is about, and runs
# the ATPs on the problems.
#
# Usage: check-consistency.sh [shapes].  With "shapes", only the applied
# typing canaries, whose dumps need no prover, are compiled, and only the
# assertions on the text of their problems are made: no prover is run.
# consistency_canaries.v requires extraction_deptypes.vo, whose compilation
# runs the ATPs, so the assertions on its problems are made with the provers.
set -eu

mode=${1:-all}
case "$mode" in
  all|shapes) ;;
  *) echo "consistency canary FAILED: unknown mode $mode (expected all or shapes)" >&2; exit 1 ;;
esac

TIMEOUT=${CONSISTENCY_TIMEOUT:-15}
# The limit of the positive canaries at 1024 premises that E gives up on,
# where Vampire is the only prover asked: three times the longest Vampire
# takes on them, so that a slower or a loaded machine does not fail them.  The
# job ends when Vampire answers, so the limit costs time only when it fails.
LARGE_TIMEOUT=${CONSISTENCY_LARGE_TIMEOUT:-100}
TMPDIR_BASE=${TMPDIR:-/tmp}

# The statuses `timeout` reports when it has to kill the command it wraps: 124
# for its default SIGTERM, and 128 + 9 for the SIGKILL we ask it for.
TIMEOUT_SIGTERM_STATUS=124
TIMEOUT_SIGKILL_STATUS=137

# The statuses a prover job reports to reap_jobs.  2 is a definitive failure
# that must fail the whole canary run; 3 says the prover delivered no verdict
# at all (it was killed at its wall-clock limit, or it crashed), which is not a
# failure but must not be read as "did not prove" either.
JOB_FAILED_STATUS=2
JOB_INCONCLUSIVE_STATUS=3

# The cleanup trap below cannot run when the script is hard-killed (SIGKILL, or
# a session teardown that kills the process group), and each run leaves over a
# hundred megabytes of TPTP problems behind.  Sweep our own leftovers first, as
# src/plugin/opt.ml does for invocation directories.  The sweep is confined to
# directories of this name form that we own and that nothing has touched for a
# day, so a concurrent run is never disturbed.
sweep_stale_tmpdirs() {
  find "$TMPDIR_BASE" -maxdepth 1 -type d -name 'coqhammer-consistency.*' \
    -user "$(id -u)" -mtime +0 -exec rm -rf {} + 2>/dev/null || true
}
sweep_stale_tmpdirs

tmpdir=$(mktemp -d "$TMPDIR_BASE/coqhammer-consistency.XXXXXX")
cleanup() {
  rm -rf "$tmpdir"
}
trap cleanup EXIT HUP INT TERM

fail() {
  echo "consistency canary FAILED: $*" >&2
  exit 1
}

# shellcheck source=tests/plugin/atp-lib.sh
. "$(dirname "$0")/atp-lib.sh"

show_prover_output() {
  prover=$1
  out=$2
  label=$3

  echo "----- $prover output for $label -----" >&2
  cat "$out" >&2
}

positive_integer() {
  case "$1" in
    ''|*[!0-9]*|0) return 1 ;;
    *) return 0 ;;
  esac
}

detect_workers() {
  cores=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)
  case "$cores" in
    ''|*[!0-9]*|0) cores=1 ;;
  esac

  if [ -n "${CONSISTENCY_JOBS:-}" ]; then
    positive_integer "$CONSISTENCY_JOBS" || fail "CONSISTENCY_JOBS must be a positive integer"
    if [ "$CONSISTENCY_JOBS" -lt "$cores" ]; then
      cores=$CONSISTENCY_JOBS
    fi
    echo "$cores"
    return
  fi

  per_job_mb=${CONSISTENCY_MEMORY_PER_JOB_MB:-2048}
  reserve_mb=${CONSISTENCY_RESERVE_MB:-4096}
  positive_integer "$per_job_mb" || fail "CONSISTENCY_MEMORY_PER_JOB_MB must be a positive integer"
  positive_integer "$reserve_mb" || fail "CONSISTENCY_RESERVE_MB must be a positive integer"

  available_kb=$(awk '$1 == "MemAvailable:" { print $2; exit }' /proc/meminfo 2>/dev/null || true)
  case "$available_kb" in
    ''|*[!0-9]*) echo "$cores"; return ;;
  esac

  reserve_kb=$((reserve_mb * 1024))
  per_job_kb=$((per_job_mb * 1024))
  if [ "$available_kb" -le "$reserve_kb" ]; then
    echo 1
    return
  fi

  memory_workers=$(( (available_kb - reserve_kb) / per_job_kb ))
  [ "$memory_workers" -ge 1 ] || memory_workers=1
  if [ "$memory_workers" -lt "$cores" ]; then
    echo "$memory_workers"
  else
    echo "$cores"
  fi
}

next_job_id=0
job_pids=
job_count=0
job_successes=0

run_job() {
  trap - EXIT HUP INT TERM
  mode=$1
  prover=$2
  problem=$3
  timeout=$4
  label=$5
  out=$6

  case "$mode:$prover" in
    negative:E) run_eprover run_eprover_on "$problem" "$timeout" "$label" "$out" ;;
    refutation:E)
      run_eprover run_eprover_refutation_on "$problem" "$timeout" "$label" "$out" ;;
    negative:Vampire) run_vampire run_vampire_on "$problem" "$timeout" "$label" "$out" ;;
    refutation:Vampire)
      run_vampire run_vampire_refutation_on "$problem" "$timeout" "$label" "$out" ;;
    negative:Z3|refutation:Z3) run_z3 "$problem" "$timeout" "$label" "$out" ;;
    negative:CVC4|refutation:CVC4) run_cvc4 "$problem" "$timeout" "$label" "$out" ;;
    positive:E) try_eprover_theorem "$problem" "$timeout" "$label" "$out" ;;
    positive:Vampire) try_vampire_theorem "$problem" "$timeout" "$label" "$out" ;;
    positive:Z3) try_z3_theorem "$problem" "$timeout" "$label" "$out" ;;
    positive:CVC4) try_cvc4_theorem "$problem" "$timeout" "$label" "$out" ;;
    *) echo "consistency canary FAILED: unknown ATP job $mode:$prover" >&2; exit 1 ;;
  esac
}

# Each pending job is recorded as a "pid:job_dir" token so that reap_jobs can
# recover the mode and label of the job that actually failed from that job's
# own directory, rather than a single global shared by every pending job
# (which a later start_job call could clobber before the earlier jobs it
# queued were reaped).
reap_jobs() {
  batch_failed=0
  failed_label=
  for entry in $job_pids; do
    pid=${entry%%:*}
    dir=${entry#*:}
    if wait "$pid"; then
      job_successes=$((job_successes + 1))
    else
      status=$?
      mode=$(cat "$dir/mode" 2>/dev/null || true)
      if [ "$mode" != positive ] || [ "$status" -eq "$JOB_FAILED_STATUS" ]; then
        batch_failed=1
        failed_label=$(cat "$dir/label" 2>/dev/null || true)
      fi
    fi
  done
  job_pids=
  job_count=0

  if [ "$batch_failed" -ne 0 ]; then
    fail "a consistency prover check failed for $failed_label"
  fi
}

start_job() {
  mode=$1
  prover=$2
  problem=$3
  timeout=$4
  label=$5
  out=$6

  job_dir="$tmpdir/jobs/$next_job_id"
  next_job_id=$((next_job_id + 1))
  mkdir -p "$job_dir"
  printf '%s\n' "$mode" >"$job_dir/mode"
  printf '%s\n' "$label" >"$job_dir/label"
  [ -n "$out" ] || out="$job_dir/$prover.out"

  run_job "$mode" "$prover" "$problem" "$timeout" "$label" "$out" &
  job_pids="$job_pids $!:$job_dir"
  job_count=$((job_count + 1))
  if [ "$job_count" -ge "$WORKERS" ]; then
    reap_jobs
  fi
}

note_nonzero_exit() {
  prover=$1
  status=$2
  out=$3
  label=$4
  # The bound, in seconds, that the `timeout` wrapper the prover ran under
  # enforces, so that the statuses and the diagnostics that wrapper produces
  # can be told apart from the prover's own.  Empty when the prover ran
  # unwrapped.
  wall_limit=${5:-}

  # Set for the callers that must not read a verdict out of the output of a
  # prover that never delivered one.
  prover_inconclusive=0

  if [ -n "$wall_limit" ] &&
     { [ "$status" -eq "$TIMEOUT_SIGTERM_STATUS" ] ||
       [ "$status" -eq "$TIMEOUT_SIGKILL_STATUS" ]; }; then
    prover_inconclusive=1
    echo "NOTE: $prover was killed at the ${wall_limit}s wall-clock limit on $label; treating the result as inconclusive"
    return 0
  fi

  # `timeout` prints its own lines into the captured output, and they can
  # report a core dump left behind by the prover it killed; read only what the
  # prover itself wrote when deciding whether it crashed.  A portfolio prover
  # also reports the crashes of the strategy processes it forks while itself
  # surviving to deliver a verdict, so this says nothing about whether the
  # prover answered: the captured output is still classified by the caller.
  if [ "$status" -gt 128 ] ||
     grep -Ev '^timeout: ' "$out" |
       grep -Eiq 'segmentation fault|sigsegv|dumped core|core dumped|aborted|assertion.*failed|bus error|floating point exception|illegal instruction'; then
    prover_inconclusive=1
    echo "NOTE: $prover reported a crash while checking $label; not treating the nonzero exit as a failure"
    return 0
  fi

  case "$status" in
    8)
      echo "NOTE: $prover exited with status 8 (resource exhaustion) on $label; treating the result as inconclusive"
      ;;
    *)
      echo "NOTE: $prover exited with status $status on $label; treating the result as inconclusive"
      ;;
  esac
  return 0
}

# Classifies the answer <out> of <prover>, run for <timeout> seconds on a
# problem it must not prove, and marks the answer of a search with the file
# <out>.searched, which require_searched counts.
check_unprovable_status() {
  prover=$1
  out=$2
  label=$3
  timeout=$4
  answer=$(atp_answer "$out")

  if [ "$answer" = proof ]; then
    show_prover_output "$prover" "$out" "$label"
    fail "$prover proved a false consistency canary for $label"
  fi

  if grep -Eiq '(syntax|parse|parser)[[:space:]_-]*error' "$out"; then
    show_prover_output "$prover" "$out" "$label"
    fail "$prover reported a parser error on $label"
  fi

  if grep -Eiq 'unsupported|exception' "$out"; then
    echo "NOTE: $prover reported an unsupported feature or exception on $label; skipping this prover for this check" >&2
    return 0
  fi

  search=$(atp_search "$out" "$timeout")
  if [ "$search" != searched ]; then
    echo "NOTE: $prover $search on $label; not checked by $prover" >&2
    return 0
  fi
  : >"$out.searched"

  if [ "$answer" = countermodel ]; then
    return 0
  fi

  echo "NOTE: $prover did not report an explicit satisfiable/counter-satisfiable status for $label" >&2
  return 0
}

check_provable_status() {
  prover=$1
  out=$2
  label=$3

  if grep -Eiq '(syntax|parse|parser)[[:space:]_-]*error' "$out"; then
    show_prover_output "$prover" "$out" "$label"
    echo "consistency canary FAILED: $prover reported a parser error on $label" >&2
    return "$JOB_FAILED_STATUS"
  fi

  grep -Eq 'SZS status Theorem' "$out"
}

# Runs E, through <runner> of atp-lib.sh, on a problem it must not prove.
run_eprover() {
  runner=$1
  problem=$2
  timeout=$3
  label=$4
  out=$5

  echo "CHECK: E consistency on $label"
  if "$runner" "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "E" "$status" "$out" "$label" "$atp_wall_limit"; then
      return 1
    fi
  fi
  check_unprovable_status "E" "$out" "$label" "$timeout"
}

# Runs Vampire, through <runner> of atp-lib.sh, on a problem it must not
# prove.
run_vampire() {
  runner=$1
  problem=$2
  timeout=$3
  label=$4
  out=$5

  echo "CHECK: Vampire consistency on $label"
  if "$runner" "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "Vampire" "$status" "$out" "$label" "$atp_wall_limit"; then
      return 1
    fi
  fi
  check_unprovable_status "Vampire" "$out" "$label" "$timeout"
}

run_z3() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: Z3 consistency on $label"
  if [ "$z3_style" = z3_tptp ]; then
    if "$z3_bin" -c -t:"$timeout" -file:"$problem" >"$out" 2>&1; then
      :
    else
      status=$?
      if ! note_nonzero_exit "Z3" "$status" "$out" "$label"; then
        return 1
      fi
    fi
  else
    if "$z3_bin" -tptp -t:$((timeout * 1000)) "$problem" >"$out" 2>&1; then
      :
    else
      status=$?
      if ! note_nonzero_exit "Z3" "$status" "$out" "$label"; then
        return 1
      fi
    fi
  fi
  check_unprovable_status "Z3" "$out" "$label" "$timeout"
}

# CVC4 does not reliably honour its own --tlimit on these problems: it can run
# for minutes past the limit inside quantifier instantiation, so the external
# wrapper is the real bound.  Kill it outright rather than with the wrapper's
# default SIGTERM, whose handler in CVC4 exits through abort(): that leaves a
# core file behind for every check and makes `timeout` announce the core dump
# in the captured output.
invoke_cvc4() {
  problem=$1
  timeout=$2
  out=$3

  if [ "$atp_have_timeout" -eq 1 ]; then
    # A second beyond CVC4's own --tlimit, so that the wrapper fires only when
    # --tlimit did not; cvc4_wall_limit records the bound it enforces for the
    # diagnostics.
    cvc4_wall_limit=$((timeout + 1))
    timeout -s KILL "$cvc4_wall_limit" cvc4 --tlimit "$((timeout * 1000))" "$problem" >"$out" 2>&1
  else
    cvc4_wall_limit=
    cvc4 --tlimit "$((timeout * 1000))" "$problem" >"$out" 2>&1
  fi
}

run_cvc4() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: CVC4 consistency on $label"
  if invoke_cvc4 "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "CVC4" "$status" "$out" "$label" "$cvc4_wall_limit"; then
      return 1
    fi
  fi
  check_unprovable_status "CVC4" "$out" "$label" "$timeout"
}

try_eprover_theorem() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: E proves $label"
  if run_eprover_on "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "E" "$status" "$out" "$label" "$atp_wall_limit"; then
      return 1
    fi
    if [ "$prover_inconclusive" -eq 1 ]; then
      return "$JOB_INCONCLUSIVE_STATUS"
    fi
  fi
  check_provable_status "E" "$out" "$label"
}

try_vampire_theorem() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: Vampire proves $label"
  if run_vampire_on "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "Vampire" "$status" "$out" "$label" "$atp_wall_limit"; then
      return 1
    fi
    if [ "$prover_inconclusive" -eq 1 ]; then
      return "$JOB_INCONCLUSIVE_STATUS"
    fi
  fi
  check_provable_status "Vampire" "$out" "$label"
}

try_z3_theorem() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: Z3 proves $label"
  if [ "$z3_style" = z3_tptp ]; then
    if "$z3_bin" -c -t:"$timeout" -file:"$problem" >"$out" 2>&1; then
      :
    else
      status=$?
      if ! note_nonzero_exit "Z3" "$status" "$out" "$label"; then
        return 1
      fi
    fi
  else
    if "$z3_bin" -tptp -t:$((timeout * 1000)) "$problem" >"$out" 2>&1; then
      :
    else
      status=$?
      if ! note_nonzero_exit "Z3" "$status" "$out" "$label"; then
        return 1
      fi
    fi
  fi
  if grep -Eiq '(syntax|parse|parser)[[:space:]_-]*error' "$out"; then
    show_prover_output "Z3" "$out" "$label"
    echo "consistency canary FAILED: Z3 reported a parser error on $label" >&2
    return "$JOB_FAILED_STATUS"
  fi
  grep -Eq 'SZS status (Theorem|Unsatisfiable)|^unsat$' "$out"
}

try_cvc4_theorem() {
  problem=$1
  timeout=$2
  label=$3
  out=$4

  echo "CHECK: CVC4 proves $label"
  if invoke_cvc4 "$problem" "$timeout" "$out"; then
    :
  else
    status=$?
    if ! note_nonzero_exit "CVC4" "$status" "$out" "$label" "$cvc4_wall_limit"; then
      return 1
    fi
    # A prover that was killed or crashed left no verdict behind: report it as
    # inconclusive rather than classifying its truncated output below, which
    # would read the missing proof as a definitive "did not prove".  Any other
    # nonzero exit, a parse error in particular, is still classified.
    if [ "$prover_inconclusive" -eq 1 ]; then
      return "$JOB_INCONCLUSIVE_STATUS"
    fi
  fi
  if grep -Eiq '(syntax|parse|parser)[[:space:]_-]*error' "$out"; then
    show_prover_output "CVC4" "$out" "$label"
    echo "consistency canary FAILED: CVC4 reported a parser error on $label" >&2
    return "$JOB_FAILED_STATUS"
  fi
  grep -Eq 'SZS status (Theorem|Unsatisfiable)|^unsat$' "$out"
}

# Queues a job of <mode> on <problem> for every installed prover: negative
# for a problem with a conjecture of its own, asked as the hammer asks it,
# refutation for a refutation question of atp-lib.sh.
queue_unprovable() {
  mode=$1
  problem=$2
  timeout=$3
  label=$4
  [ -f "$problem" ] || fail "missing dumped problem $problem"
  if [ "$have_eprover" -eq 1 ]; then
    start_job "$mode" E "$problem" "$timeout" "$label" ""
  fi
  if [ "$have_vampire" -eq 1 ]; then
    start_job "$mode" Vampire "$problem" "$timeout" "$label" ""
  fi
  if [ "$have_z3" -eq 1 ]; then
    start_job "$mode" Z3 "$problem" "$timeout" "$label" ""
  fi
  if [ "$have_cvc4" -eq 1 ]; then
    start_job "$mode" CVC4 "$problem" "$timeout" "$label" ""
  fi
}

# Helper kept separate for negative consistency checks: those tests can pass an
# already-formed conjecture here and assert that ATPs do not prove it.
assert_unprovable_problem() {
  queue_unprovable negative "$@"
}

# The axioms of <problem> are not contradictory: no prover refutes them.
check_index=0
assert_unprovable() {
  source_problem=$1
  timeout=$2

  false_problem=$tmpdir/false-$check_index.p
  check_index=$((check_index + 1))
  write_false_variant "$source_problem" "$false_problem"

  queue_unprovable refutation "$false_problem" "$timeout" "$source_problem"
}

# Fails unless every problem the provers had to find no proof of was searched
# by one of them: an answer that is not that of a search checks nothing.  No
# job may be pending.
require_searched() {
  unsearched=$(
    for dir in "$tmpdir"/jobs/*/; do
      [ -f "$dir/mode" ] || continue
      [ "$(cat "$dir/mode")" != positive ] || continue
      if ls "$dir"/*.searched >/dev/null 2>&1; then
        searched=1
      else
        searched=0
      fi
      printf '%s\t%s\n' "$searched" "$(cat "$dir/label")"
    done |
      awk -F '\t' '
        { seen[$2] = 1; if ($1) ok[$2] = 1 }
        END { for (l in seen) if (!(l in ok)) print l }'
  )
  [ -z "$unsearched" ] ||
    fail "no installed prover searched: $(printf '%s\n' "$unsearched" | tr '\n' ' ')"
}

make_bad_successor_problem() {
  source_problem=$1
  bad_problem=$2
  label=$3

  require_one_conjecture "$source_problem"

  goal_line=$(grep '^fof(.*,[[:space:]]*conjecture,[[:space:]]*' "$source_problem")
  lhs=$(printf '%s\n' "$goal_line" |
    sed -n 's/^fof(.*,[[:space:]]*conjecture,[[:space:]]*.*(\([A-Za-z0-9_][A-Za-z0-9_]*(V[^)]*)\)[[:space:]]*=[[:space:]]*\([A-Za-z0-9_][A-Za-z0-9_]*\)).*$/\1/p')
  zero_symbol=$(printf '%s\n' "$goal_line" |
    sed -n 's/^fof(.*,[[:space:]]*conjecture,[[:space:]]*.*(\([A-Za-z0-9_][A-Za-z0-9_]*(V[^)]*)\)[[:space:]]*=[[:space:]]*\([A-Za-z0-9_][A-Za-z0-9_]*\)).*$/\2/p')
  [ -n "$lhs" ] || fail "could not find the dumped conclusion function in $source_problem for $label"
  [ -n "$zero_symbol" ] || fail "could not find the dumped zero constructor in $source_problem for $label"

  successor_line=$(awk -v zero="$zero_symbol" 'index($0, " = " zero ") | ?[") { print; exit }' "$source_problem")
  [ -n "$successor_line" ] || fail "could not find the successor constructor line in $source_problem for $label"
  successor_symbol=$(printf '%s\n' "$successor_line" |
    sed -n 's/.*& (.* = \([A-Za-z0-9_][A-Za-z0-9_]*\)(.*/\1/p')
  [ -n "$successor_symbol" ] || fail "could not find the successor constructor symbol in $source_problem for $label"

  function_symbol=${lhs%%(*}
  arglist=${lhs#"$function_symbol("}
  arglist=${arglist%)}
  [ -n "$arglist" ] || fail "could not determine the arity of $function_symbol in $source_problem for $label"
  arity=$(printf '%s\n' "$arglist" | awk -F, '{ print NF }')

  args=
  i=0
  while [ "$i" -lt "$arity" ]; do
    if [ "$i" -eq 0 ]; then
      args=$zero_symbol
    else
      args=$args,$zero_symbol
    fi
    i=$((i + 1))
  done

  bad_term="$function_symbol($args)"
  conjecture="fof(goal, conjecture, $bad_term = $successor_symbol($bad_term))."
  awk -v conjecture="$conjecture" '
    /^fof\(.*,[[:space:]]*conjecture,[[:space:]]*/ { print conjecture; next }
    { print }
  ' "$source_problem" >"$bad_problem"
}

# Writes to <out> the problem whose only formula is the inversion axiom of
# the family <name> of consistency_canaries.v in <problem>, as its
# conjecture.
write_inverse_conjecture() {
  problem=$1
  name=$2
  out=$3

  sed -n "s/^fof('\\(\\\$_inversion_consistency_canaries\\.$name\\)', axiom, /fof('\\1', conjecture, /p" \
    "$problem" >"$out"
  [ -s "$out" ] || fail "$problem lacks the inverse of $name"
}

# Whether the prover <name> (E, Vampire, Z3 or CVC4) is installed.
have_prover() {
  case "$1" in
    E) [ "$have_eprover" -eq 1 ] ;;
    Vampire) [ "$have_vampire" -eq 1 ] ;;
    Z3) [ "$have_z3" -eq 1 ] ;;
    CVC4) [ "$have_cvc4" -eq 1 ] ;;
    *) fail "unknown prover $1" ;;
  esac
}

# Runs the installed provers among <provers> on <problem> for <timeout>
# seconds each and sets job_successes to the number of them that proved it;
# each prover's output is left in $tmpdir/jobs/positive-<prover>.out.  No
# other job may be pending, since reap_jobs counts every job it reaps.
run_provable() {
  problem=$1
  timeout=$2
  label=$3
  provers=$4
  job_successes=0

  [ -f "$problem" ] || fail "missing dumped problem $problem"
  for prover in $provers; do
    if have_prover "$prover"; then
      start_job positive "$prover" "$problem" "$timeout" "$label" \
        "$tmpdir/jobs/positive-$prover.out"
    fi
  done
  if [ "$job_count" -gt 0 ]; then
    reap_jobs
  fi
}

# Fails unless one of the installed provers among <provers> (all four by
# default) proves <problem> within <timeout> seconds.
assert_provable() {
  problem=$1
  timeout=$2
  label=$3
  provers=${4:-E Vampire Z3 CVC4}

  run_provable "$problem" "$timeout" "$label" "$provers"
  if [ "$job_successes" -eq 0 ]; then
    for prover in $provers; do
      if have_prover "$prover"; then
        show_prover_output "$prover" "$tmpdir/jobs/positive-$prover.out" "$label"
      fi
    done
    fail "no available prover among $provers reported a proving status for $label"
  fi
}

# Prints, for each installed prover among <provers>, whether it proves
# <problem> within <timeout> seconds, and asserts nothing.
report_provable() {
  problem=$1
  timeout=$2
  label=$3
  provers=$4

  run_provable "$problem" "$timeout" "$label" "$provers"
  for prover in $provers; do
    if have_prover "$prover"; then
      if grep -Eq 'SZS status Theorem' "$tmpdir/jobs/positive-$prover.out"; then
        echo "REPORT: $prover proves $label"
      else
        echo "REPORT: $prover does not prove $label"
      fi
    fi
  done
}

# Fails unless <problem> has a line beginning with <prefix>.
require_problem_line() {
  problem=$1
  prefix=$2
  label=$3

  [ -f "$problem" ] || fail "missing dumped problem $problem"
  awk -v prefix="$prefix" 'index($0, prefix) == 1 { found = 1 } END { exit !found }' \
    "$problem" || fail "$problem lacks $label (a line beginning with: $prefix)"
}

# Fails unless <problem> holds a membership bridge whose left side is the
# typing atom that begins with <atom>.
require_problem_bridge() {
  problem=$1
  atom=$2
  label=$3

  [ -f "$problem" ] || fail "missing dumped problem $problem"
  awk -v atom="$atom" '
    index($0, "fof(\047$_member_") == 1 {
      sub(/^[^!]*![[][^]]*[]]:[(]/, "")
      if (index($0, atom) == 1) found = 1
    }
    END { exit !found }' "$problem" ||
    fail "$problem lacks $label (a \$_member_ axiom whose left side begins with: $atom)"
}

# The statement of q_all, which every membership bridge canary has among its
# hypotheses, and the typing atom of bool.
bridge_q_all="fof('q_all', axiom, ![V0__A]:(cType___24t(V0__A) => ![V1__a]:(t(V1__a, V0__A) => cconsistency__canaries_2eQ___24a2(V0__A,V1__a))))."
bridge_bool_atom=cCorelib_2eInit_2eDatatypes_2ebool___24t\(

# Fails unless the membership bridge canary <problem> holds the statement of
# q_all and the bridge of its type, whose typing atom begins with <atom>.
require_bridge_canary() {
  require_problem_line "$1" "$bridge_q_all" "the statement of q_all"
  require_problem_bridge "$1" "$2" "the membership bridge of its type"
}

# Fails unless <problem> holds, for each constant <constant>..., its typing
# axiom and its applied typing axiom.
require_problem_typing_pairs() {
  problem=$1
  shift
  for constant in "$@"; do
    require_problem_line "$problem" "fof('\$_typeof_$constant', axiom, " \
      "the typing of $constant"
    require_problem_line "$problem" "fof('\$_typeof_$constant\$applied', axiom, " \
      "the applied typing of $constant"
  done
}

# The name of the conjecture of <problem>.
conjecture_name() {
  sed -n "s/^fof('\([^']*\)', conjecture, .*/\1/p" "$1"
}

# Whether one of the provers <provers> proved the problem whose outputs are
# <stem>.<prover>.out.
proved_by() {
  proved_stem=$1
  shift
  for proved_prover in "$@"; do
    if grep -Eq 'SZS status Theorem' "$proved_stem.$proved_prover.out" \
         2>/dev/null; then
      return 0
    fi
  done
  return 1
}

# Derives each axiom of <problem> whose name matches the extended regular
# expression <pattern> from that problem with its conjecture and every such
# axiom removed: Vampire is asked first, and E where Vampire fails.  The key
# of an axiom is its name with the matches of the extended regular
# expressions <prefix> and <suffix> removed.  Fails if the axioms do not
# number by key as the <key>:<count>... list says, or if neither prover
# derives one of them; the axioms of the keys of the space-separated list
# <unposed> are counted and not posed.  The variables are named apart from
# those of start_job and reap_jobs, which it calls.
derive_axioms() {
  rules_problem=$1
  rules_pattern=$2
  rules_prefix=$3
  rules_suffix=$4
  rules_unposed=$5
  shift 5
  rules_stem=$tmpdir/$(basename "$rules_problem" .p)

  require_one_conjecture "$rules_problem"
  awk -v rules="$rules_stem.rules" -v base="$rules_stem.base" \
      -v keys="$rules_stem.keys" -v pattern="$rules_pattern" \
      -v prefix="$rules_prefix" -v suffix="$rules_suffix" '
    $0 ~ "^fof[(]\047" pattern "\047, axiom, " {
      print > rules
      key = $0
      sub(/^fof[(]\047/, "", key)
      sub(/\047.*/, "", key)
      sub(prefix, "", key)
      sub(suffix, "", key)
      print key > keys
      next
    }
    $0 !~ /^fof[(].*,[[:space:]]*conjecture,/ { print > base }' \
    "$rules_problem"
  [ -f "$rules_stem.rules" ] || fail "$rules_problem holds no axiom to derive"
  [ $(($(wc -l <"$rules_stem.rules") + $(wc -l <"$rules_stem.base") + 1)) \
    -eq "$(wc -l <"$rules_problem")" ] ||
    fail "$rules_problem: the axioms and the rest do not make up the problem"
  rules_found=$(sort "$rules_stem.keys" | uniq -c |
    awk '{ print $2 ":" $1 }')
  rules_expected=$(printf '%s\n' "$@" | sort)
  [ "$rules_found" = "$rules_expected" ] ||
    fail "$rules_problem: the axioms number $(echo $rules_found)," \
      "not $(echo $rules_expected)"

  rules_posed=
  rule_index=0
  while IFS= read -r rule && IFS= read -r key <&3; do
    rule_index=$((rule_index + 1))
    case " $rules_unposed " in
      *" $key "*) continue ;;
    esac
    { cat "$rules_stem.base"; printf '%s\n' "$rule" |
        sed 's/, axiom, /, conjecture, /'; } >"$rules_stem-$rule_index.p"
    rules_posed="$rules_posed $rule_index"
  done <"$rules_stem.rules" 3<"$rules_stem.keys"
  for rules_prover in Vampire E; do
    have_prover "$rules_prover" || continue
    for rule_index in $rules_posed; do
      proved_by "$rules_stem-$rule_index" Vampire E ||
        start_job positive "$rules_prover" "$rules_stem-$rule_index.p" \
          "$TIMEOUT" "$(conjecture_name "$rules_stem-$rule_index.p")" \
          "$rules_stem-$rule_index.$rules_prover.out"
    done
    if [ "$job_count" -gt 0 ]; then
      reap_jobs
    fi
  done
  for rule_index in $rules_posed; do
    proved_by "$rules_stem-$rule_index" Vampire E ||
      fail "neither Vampire nor E derives" \
        "$(conjecture_name "$rules_stem-$rule_index.p") from $rules_problem"
  done
}

# Derives each pattern rule $_inversion_<family>$<n> of the canaries of
# pattern_rule_canaries.v in <problem> (derive_axioms), keyed by <family>:
# the arguments after <problem> are those of derive_axioms after its
# <suffix>.
derive_pattern_rules() {
  pattern_rules_problem=$1
  shift
  derive_axioms "$pattern_rules_problem" '[$]_inversion_[^$]*[$][0-9]+' \
    '^[$]_inversion_pattern_rule_canaries[.]' '[$][0-9]+$' "$@"
}

# Fails unless E or Vampire refutes the axioms of <problem>, asked as a
# refutation question of atp-lib.sh for <timeout> seconds.  No job may be
# pending.
assert_refuted() {
  refuted_problem=$1
  refuted_stem=$tmpdir/$(basename "$refuted_problem" .p)-refuted
  write_false_variant "$refuted_problem" "$refuted_stem.p"
  for refuted_prover in Vampire E; do
    have_prover "$refuted_prover" || continue
    case $refuted_prover in
      Vampire) run_vampire_refutation_on "$refuted_stem.p" "$2" \
                 "$refuted_stem.Vampire.out" || true ;;
      E) run_eprover_refutation_on "$refuted_stem.p" "$2" \
           "$refuted_stem.E.out" || true ;;
    esac
    if [ "$(atp_answer "$refuted_stem.$refuted_prover.out")" = proof ]; then
      echo "CHECK: $refuted_prover refutes $refuted_problem"
      return 0
    fi
  done
  fail "neither Vampire nor E refutes $refuted_problem"
}

# Compiles the canary sources <fixture>.v... in this directory, in order, with
# their problems dumped into the private temporary directory (kept out of the
# source tree via COQHAMMER_DUMP_DIR).
COQC=${COQC:-rocq c}
compile_canaries() {
  for fixture in "$@"; do
    echo "GEN: dumping the canaries of $fixture.v into $tmpdir"
    COQHAMMER_DUMP_DIR="$tmpdir" $COQC "$fixture.v" >"$tmpdir/$fixture.log" 2>&1 \
      || { cat "$tmpdir/$fixture.log" >&2; fail "compiling $fixture.v"; }
  done
}

# Applied typing, with every guard of the inversion axioms present.  Each
# problem must hold the formulas its proof needs before the provers are
# asked: the inverse of vec at a compound type parameter, whose guard at that
# parameter follows from the applied typing of the type formers; vlen_spec,
# applied at the index of an application of vapp; q_all, whose guards at
# list bool and b :: l follow from the typing of bool, the bridge of bool and
# the applied typing of list and cons; and, under Hammer DataPatternRules,
# the rule of vec at the pattern vec A (S k), applied at the index S n + m.
at_defs=applied_typing_defs
dt=Corelib.Init.Datatypes
at_vec_inverse="fof('\$_inversion_$at_defs.vec', axiom, "
nat_typing="fof('\$_typeof_$dt.nat', axiom, "
bool_typing="fof('\$_typeof_$dt.bool', axiom, "

compile_canaries applied_typing_defs applied_typing_canaries
require_problem_line "$tmpdir/applied-typing-m01.p" "$at_vec_inverse" "the inverse of vec"
require_problem_typing_pairs "$tmpdir/applied-typing-m01.p" "$at_defs.vec" "$dt.S"
require_problem_line "$tmpdir/applied-typing-m02.p" "$at_vec_inverse" "the inverse of vec"
require_problem_line "$tmpdir/applied-typing-m02.p" "$nat_typing" "the typing of nat"
require_problem_typing_pairs "$tmpdir/applied-typing-m02.p" "$at_defs.vec" "$dt.list" "$dt.S"
require_problem_line "$tmpdir/applied-typing-f01.p" \
  "fof('$at_defs.vlen_spec', axiom, " "vlen_spec"
require_problem_typing_pairs "$tmpdir/applied-typing-f01.p" "$at_defs.vapp" Corelib.Init.Nat.add
require_problem_line "$tmpdir/applied-typing-a01.p" \
  "fof('\$_inversion_$at_defs.vec\$2', axiom, " "the rule of vec at S(k)"

if [ "$mode" = shapes ]; then
  echo "consistency canary shapes passed"
  exit 0
fi

# The remaining canaries are checked by the provers.
WORKERS=$(detect_workers)
echo "INFO: using $WORKERS ATP workers"

have_eprover=0
have_vampire=0
have_z3=0
have_cvc4=0
z3_bin=
z3_style=

if command -v eprover >/dev/null 2>&1; then
  have_eprover=1
else
  echo "SKIP: eprover not found; skipping E consistency checks"
fi
if command -v vampire >/dev/null 2>&1; then
  have_vampire=1
else
  echo "SKIP: vampire not found; skipping Vampire consistency checks"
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
  echo "SKIP: z3 with TPTP support not found; skipping Z3 consistency checks"
fi

if command -v cvc4 >/dev/null 2>&1; then
  have_cvc4=1
else
  echo "SKIP: cvc4 not found; skipping CVC4 consistency checks"
fi

if [ "$atp_have_timeout" -eq 0 ]; then
  echo "SKIP: timeout not found; E, Vampire and CVC4 are bounded only by their own limits" >&2
fi

if [ "$have_eprover" -eq 0 ] && [ "$have_vampire" -eq 0 ] &&
   [ "$have_z3" -eq 0 ] && [ "$have_cvc4" -eq 0 ]; then
  fail "no supported ATP binary found; dumped consistency canaries were not ATP-checked"
fi

compile_canaries consistency_canaries pattern_rule_canaries \
  local_fact_canaries

require_bridge_canary "$tmpdir/applied-typing-list-bool.p" "$bridge_bool_atom"
require_problem_line "$tmpdir/applied-typing-list-bool.p" "$bool_typing" "the typing of bool"
require_problem_typing_pairs "$tmpdir/applied-typing-list-bool.p" "$dt.cons" "$dt.list"

assert_provable "$tmpdir/transport-tr-refl.p" "$TIMEOUT" "transport tr reflexivity"

# A polymorphic lemma used at an enumeration or a subset type, through the
# membership bridge of that type.  Each problem must hold q_all and that
# bridge before the provers are asked; the predicate of the subset type is the
# symbol its conjecture has.
for problem in bridge-bool-true bridge-bool-var bridge-bool-var-1024; do
  require_bridge_canary "$tmpdir/$problem.p" "$bridge_bool_atom"
done
subset_predicate=$(sed -n "s/^fof('_HAMMER_GOAL', conjecture, .*sig___24a2(cCorelib_2eInit_2eDatatypes_2enat,\(c_24__lam__[0-9]*\)).*/\1/p" \
  "$tmpdir/bridge-subset.p")
[ -n "$subset_predicate" ] ||
  fail "$tmpdir/bridge-subset.p (no subset of nat in its conjecture)"
require_bridge_canary "$tmpdir/bridge-subset.p" \
  "cCorelib_2eInit_2eSpecif_2esig___24t(cCorelib_2eInit_2eDatatypes_2enat,$subset_predicate,"

assert_provable "$tmpdir/bridge-bool-true.p" "$TIMEOUT" \
  "membership bridge: Q bool true, 16 premises" "E Vampire"
assert_provable "$tmpdir/bridge-bool-var.p" "$TIMEOUT" \
  "membership bridge: Q bool b, 16 premises" "E Vampire"
# Vampire alone: E gives up without a result.
assert_provable "$tmpdir/bridge-bool-var-1024.p" "$LARGE_TIMEOUT" \
  "membership bridge: Q bool b, 1024 premises" "Vampire"
report_provable "$tmpdir/bridge-subset.p" "$TIMEOUT" \
  "membership bridge: Q {n : nat | n = 0} (exist _ 0 eq_refl), 16 premises" \
  "E Vampire"

assert_provable "$tmpdir/applied-typing-m01.p" "$TIMEOUT" \
  "applied typing: w : vec (vec A m) (S n), 1024 premises" "E Vampire"
assert_provable "$tmpdir/applied-typing-m02.p" "$TIMEOUT" \
  "applied typing: w : vec (list nat) (S n), 1024 premises" "E Vampire"
assert_provable "$tmpdir/applied-typing-f01.p" "$TIMEOUT" \
  "applied typing: vlen (vapp u v) = n + m, 1024 premises" "E Vampire"
assert_provable "$tmpdir/applied-typing-a01.p" "$TIMEOUT" \
  "applied typing: the rule of vec at S(k), 1024 premises" "E Vampire"
# Vampire alone: E gives up without a result at the limit.
assert_provable "$tmpdir/applied-typing-list-bool.p" "$LARGE_TIMEOUT" \
  "applied typing: Q (list bool) (b :: l), 1024 premises" "Vampire"

# The generic inverses of canary_tagged and canary_single, whose subject
# guards are expanded, and the membership bridge of canary_tagged.  Each
# inverse alone, as a conjecture, is a tautology: the guard of the index that
# solves the argument of the constructor is among its antecedents.
for problem in consistency-inverse-bool-index consistency-inverse-bridge; do
  require_problem_line "$tmpdir/$problem.p" \
    "fof('\$_inversion_consistency_canaries.canary_tagged', axiom, " \
    "the inverse of canary_tagged"
done
require_problem_line "$tmpdir/consistency-inverse-singleton.p" \
  "fof('\$_inversion_consistency_canaries.canary_single', axiom, " \
  "the inverse of canary_single"
require_problem_bridge "$tmpdir/consistency-inverse-bridge.p" \
  "cconsistency__canaries_2ecanary__tagged___24t(" \
  "the membership bridge of canary_tagged"
write_inverse_conjecture "$tmpdir/consistency-inverse-bool-index.p" \
  canary_tagged "$tmpdir/inverse-canary-tagged.p"
assert_provable "$tmpdir/inverse-canary-tagged.p" "$TIMEOUT" \
  "the inverse of canary_tagged alone" "E Vampire"
write_inverse_conjecture "$tmpdir/consistency-inverse-singleton.p" \
  canary_single "$tmpdir/inverse-canary-single.p"
assert_provable "$tmpdir/inverse-canary-single.p" "$TIMEOUT" \
  "the inverse of canary_single alone" "E Vampire"

# The pattern rules of the families of pattern_rule_canaries.v, each derived
# from its problem with the guards omitted, stated and closed.  Stated, the
# proof of n > 0 is a premise, and pg has no rule at tg1 n p O, where its
# rule says nothing.  Closed, the rules of pg and dg are counted and not
# posed: they state the proof field of tg1 by its typing, a HasType atom,
# from which the problem does not derive the proposition n > 0 that the
# typing of tg1 asks for; check-pattern-rules-pred.sh and
# check-pattern-rules-data.sh pin their shape.  The guarded and the closed
# problems are dumped with Hammer MembershipBridge set: with the guards
# stated, the rules of lb at true :: l and false :: l follow from the
# generic inverse only through the typing atoms of true and false at bool,
# which the bridge of bool gives.
pattern_rule_counts="G:4 Gd:4 R2:8 dg:3 ev:2 evn:1 fin:2 lb:2 lv2:3 odd:2
  pp:1 vec:2"
derive_pattern_rules "$tmpdir/pattern-rules-default.p" "" \
  $pattern_rule_counts pg:2
derive_pattern_rules "$tmpdir/pattern-rules-guarded.p" "" \
  $pattern_rule_counts pg:1
derive_pattern_rules "$tmpdir/pattern-rules-closure.p" "pg dg" \
  $pattern_rule_counts pg:2

# The local facts of local_fact_canaries.v, keyed by family, each derived
# from its problem with the guards omitted, stated and closed, the chains
# of vec and of evt among them; the fact of
# x : fin 0 is $false, and E or Vampire refutes each of its problems.  The
# facts that consult equalities, named after them, are derived with the
# axioms of the equalities among the rest of their problem.
lfc_fact="fof('\$_hinv_"
for setting in default guarded closure; do
  derive_axioms "$tmpdir/local-facts-$setting.p" '[$]_hinv_[^$]*[$][^$]*' \
    '^[$]_hinv_[^$]*[$]local_fact_canaries[.]' '' "" \
    dpair:1 ev:1 evt:1 fin:1 packet:1 vec:3
  assert_refuted "$tmpdir/local-facts-fin0-$setting.p" "$TIMEOUT"
  for fact in 'f$local_fact_canaries.fin$e' 'q$local_fact_canaries.Qp$e2$et' \
              'q2$local_fact_canaries.Qp$et2' 't$local_fact_canaries.Tp' \
              't2$local_fact_canaries.Tp'; do
    require_problem_line "$tmpdir/local-facts-eq-$setting.p" \
      "$lfc_fact$fact', axiom, " "the local fact $fact"
  done
  derive_axioms "$tmpdir/local-facts-eq-$setting.p" \
    '[$]_hinv_[^$]*[$][^$]*([$][^$]*)*' \
    '^[$]_hinv_[^$]*[$]local_fact_canaries[.]' '[$].*$' "" Qp:2 Tp:2 fin:1
done

assert_unprovable "$tmpdir/consistency-idiv.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-idiv2.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-idiv3.p" "$TIMEOUT"

bad_idiv=$tmpdir/bad-idiv.p
make_bad_successor_problem "$tmpdir/consistency-idiv.p" "$bad_idiv" \
  "idiv violated-premise unfolding instance"
assert_unprovable_problem "$bad_idiv" "$TIMEOUT" "idiv violated-premise unfolding instance"

bad_idiv2=$tmpdir/bad-idiv2.p
make_bad_successor_problem "$tmpdir/consistency-idiv2.p" "$bad_idiv2" \
  "idiv2 violated-premise unfolding instance"
assert_unprovable_problem "$bad_idiv2" "$TIMEOUT" "idiv2 violated-premise unfolding instance"

bad_idiv3=$tmpdir/bad-idiv3.p
make_bad_successor_problem "$tmpdir/consistency-idiv3.p" "$bad_idiv3" \
  "idiv3 violated-premise unfolding instance"
assert_unprovable_problem "$bad_idiv3" "$TIMEOUT" "idiv3 violated-premise unfolding instance"

assert_unprovable "$tmpdir/consistency-h.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-indexed-poly-subset.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-dsize.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-dheight.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-eq-rect.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-nat-add.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-prop-or-match.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-false-case-prop.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-empty-codomain.p" "$TIMEOUT"
# A statement about a family at a variable proposition next to a fact about
# its instance at nat.
require_problem_line "$tmpdir/consistency-wrap-prop-variable.p" \
  "fof('consistency_canaries.wrap_neq', axiom, " "wrap_neq"
assert_unprovable "$tmpdir/consistency-wrap-prop-variable.p" "$TIMEOUT"
# The inverses of canary_tagged and canary_single and the bridge of
# canary_tagged, required above.
assert_unprovable "$tmpdir/consistency-inverse-bool-index.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-inverse-singleton.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-inverse-bridge.p" "$TIMEOUT"
# The problems of the pattern rules and of the local facts, with the rules
# and the facts, derived above.
for setting in default guarded closure; do
  assert_unprovable "$tmpdir/pattern-rules-$setting.p" "$TIMEOUT"
  assert_unprovable "$tmpdir/local-facts-$setting.p" "$TIMEOUT"
  assert_unprovable "$tmpdir/local-facts-eq-$setting.p" "$TIMEOUT"
done

if [ "$job_count" -gt 0 ]; then
  reap_jobs
fi
require_searched

echo "consistency canaries passed"
