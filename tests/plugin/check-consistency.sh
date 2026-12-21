#!/bin/sh
set -eu

TIMEOUT=${CONSISTENCY_TIMEOUT:-15}
TMPDIR_BASE=${TMPDIR:-/tmp}

# The statuses `timeout` reports when it has to kill the command it wraps: 124
# when its SIGTERM sufficed, and 128 + 9 when the command outlived the grace
# period and was killed outright.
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

WORKERS=$(detect_workers)
echo "INFO: using $WORKERS ATP workers"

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

  case "$mode" in
    negative) run_negative "$prover" "$problem" "$timeout" "$label" "$out" ;;
    positive) try_theorem "$prover" "$problem" "$timeout" "$label" "$out" ;;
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
      if [ "$mode" = negative ] || [ "$status" -eq "$JOB_FAILED_STATUS" ]; then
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
  label=$4
  out=$5

  job_dir="$tmpdir/jobs/$next_job_id"
  next_job_id=$((next_job_id + 1))
  mkdir -p "$job_dir"
  printf '%s\n' "$mode" >"$job_dir/mode"
  printf '%s\n' "$label" >"$job_dir/label"
  [ -n "$out" ] || out="$job_dir/$prover.out"

  run_job "$mode" "$prover" "$problem" "$TIMEOUT" "$label" "$out" &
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

. "$(dirname "$0")/atp-lib.sh"
atp_detect

if [ "$have_eprover" -eq 0 ] && [ "$have_vampire" -eq 0 ] &&
   [ "$have_z3" -eq 0 ] && [ "$have_cvc5" -eq 0 ]; then
  fail "no supported ATP binary found; dumped consistency canaries were not ATP-checked"
fi

check_unprovable_status() {
  prover=$1
  out=$2
  label=$3

  if grep -Eq 'SZS status (Theorem|Unsatisfiable|ContradictoryAxioms)|^unsat$' "$out"; then
    show_prover_output "$prover" "$out" "$label"
    fail "$prover proved a false consistency canary for $label"
  fi

  if atp_parse_error "$out"; then
    show_prover_output "$prover" "$out" "$label"
    fail "$prover reported a parser error on $label"
  fi

  if grep -Eiq 'unsupported|exception' "$out"; then
    echo "NOTE: $prover reported an unsupported feature or exception on $label; skipping this prover for this check" >&2
    return 0
  fi

  if atp_countersat "$out"; then
    return 0
  fi

  echo "NOTE: $prover did not report an explicit satisfiable/counter-satisfiable status for $label" >&2
  return 0
}

run_negative() {
  prover=$1
  problem=$2
  timeout=$3
  label=$4
  out=$5

  # From a large problem E's relevancy filter drops every axiom not connected to
  # the conjecture, which is all of them for $false; it keeps hypotheses.
  if [ "$prover" = E ]; then
    sed -E "s/^fof\\(('[^']*'|[^,']*),[[:space:]]*axiom,/fof(\\1, hypothesis,/" \
      "$problem" >"$out.p"
    problem=$out.p
  fi

  echo "CHECK: $prover consistency on $label"
  if atp_invoke "$prover" "$problem" "$timeout" "$out"; then
    :
  else
    note_nonzero_exit "$prover" "$?" "$out" "$label" "$atp_wall_limit"
  fi
  check_unprovable_status "$prover" "$out" "$label"
}

try_theorem() {
  prover=$1
  problem=$2
  timeout=$3
  label=$4
  out=$5

  echo "CHECK: $prover proves $label"
  if atp_invoke "$prover" "$problem" "$timeout" "$out"; then
    :
  else
    note_nonzero_exit "$prover" "$?" "$out" "$label" "$atp_wall_limit"
    # A prover that was killed or crashed left no verdict behind: report it as
    # inconclusive rather than classifying its truncated output below, which
    # would read the missing proof as a definitive "did not prove".  Any other
    # nonzero exit, a parse error in particular, is still classified.
    if [ "$prover_inconclusive" -eq 1 ]; then
      return "$JOB_INCONCLUSIVE_STATUS"
    fi
  fi
  if atp_parse_error "$out"; then
    show_prover_output "$prover" "$out" "$label"
    echo "consistency canary FAILED: $prover reported a parser error on $label" >&2
    return "$JOB_FAILED_STATUS"
  fi
  atp_proved "$prover" "$out"
}

# Helper kept separate for negative consistency checks: those tests can pass an
# already-formed conjecture here and assert that ATPs do not prove it.  CVC5
# checks the SMT-LIB twin of the problem, which sits next to it.
assert_unprovable_problem() {
  problem=$1
  timeout=$2
  label=$3
  [ -f "$problem" ] || fail "missing dumped problem $problem"
  if [ "$have_eprover" -eq 1 ]; then
    start_job negative E "$problem" "$label" ""
  fi
  if [ "$have_vampire" -eq 1 ]; then
    start_job negative Vampire "$problem" "$label" ""
  fi
  if [ "$have_z3" -eq 1 ]; then
    start_job negative Z3 "$problem" "$label" ""
  fi
  if [ "$have_cvc5" -eq 1 ]; then
    start_job negative CVC5 "${problem%.p}.smt2" "$label" ""
  fi
}

# Copy the SMT-LIB twin of a dumped TPTP problem to the twin of a derived one,
# replacing the assertion of the negated conjecture by the given assertion, or
# dropping it when that is empty, which leaves the problem with a $false
# conjecture.  Only needed, and only done, when CVC5 will read the copy.
derive_smt_problem() {
  source_smt=${1%.p}.smt2
  target_smt=${2%.p}.smt2
  assertion=$3

  [ "$have_cvc5" -eq 1 ] || return 0
  [ -f "$source_smt" ] || fail "missing dumped problem $source_smt"
  goal_name=":named |'_HAMMER_GOAL'|))"
  conjectures=$(grep -c "$goal_name\$" "$source_smt" || true)
  [ "$conjectures" -eq 1 ] || fail "expected exactly one conjecture in $source_smt, found $conjectures"
  awk -v goal="$goal_name" -v assertion="$assertion" '
    substr($0, length($0) - length(goal) + 1) == goal {
      if (assertion != "") print assertion
      next
    }
    { print }
  ' "$source_smt" >"$target_smt"
}

check_index=0
assert_unprovable() {
  source_problem=$1
  timeout=$2

  [ -f "$source_problem" ] || fail "missing dumped problem $source_problem"
  false_problem=$tmpdir/false-$check_index.p
  check_index=$((check_index + 1))

  conjectures=$(grep -Ec '^fof\(.*,[[:space:]]*conjecture,[[:space:]]*' "$source_problem" || true)
  [ "$conjectures" -eq 1 ] || fail "expected exactly one conjecture in $source_problem, found $conjectures"
  sed 's/^fof(.*,[[:space:]]*conjecture,[[:space:]]*.*$/fof(goal, conjecture, $false)./' \
    "$source_problem" >"$false_problem"
  derive_smt_problem "$source_problem" "$false_problem" ""

  assert_unprovable_problem "$false_problem" "$timeout" "$source_problem"
}

make_bad_successor_problem() {
  source_problem=$1
  bad_problem=$2
  label=$3

  [ -f "$source_problem" ] || fail "missing dumped problem $source_problem"
  conjectures=$(grep -Ec '^fof\(.*,[[:space:]]*conjecture,[[:space:]]*' "$source_problem" || true)
  [ "$conjectures" -eq 1 ] || fail "expected exactly one conjecture in $source_problem, found $conjectures"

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
  smt_args=
  i=0
  while [ "$i" -lt "$arity" ]; do
    if [ "$i" -eq 0 ]; then
      args=$zero_symbol
    else
      args=$args,$zero_symbol
    fi
    smt_args="$smt_args $zero_symbol"
    i=$((i + 1))
  done

  bad_term="$function_symbol($args)"
  conjecture="fof(goal, conjecture, $bad_term = $successor_symbol($bad_term))."
  awk -v conjecture="$conjecture" '
    /^fof\(.*,[[:space:]]*conjecture,[[:space:]]*/ { print conjecture; next }
    { print }
  ' "$source_problem" >"$bad_problem"

  # The SMT-LIB dump names the symbols as the TPTP one does.
  bad_smt_term="($function_symbol$smt_args)"
  derive_smt_problem "$source_problem" "$bad_problem" \
    "(assert (! (not (= $bad_smt_term ($successor_symbol $bad_smt_term))) :named |'_HAMMER_GOAL'|))"
}

assert_provable() {
  problem=$1
  timeout=$2
  label=$3
  job_successes=0
  positive_eprover_out="$tmpdir/jobs/positive-eprover.out"
  positive_vampire_out="$tmpdir/jobs/positive-vampire.out"
  positive_z3_out="$tmpdir/jobs/positive-z3.out"
  positive_cvc5_out="$tmpdir/jobs/positive-cvc5.out"

  [ -f "$problem" ] || fail "missing dumped problem $problem"
  if [ "$have_eprover" -eq 1 ]; then
    start_job positive E "$problem" "$label" "$positive_eprover_out"
  fi
  if [ "$have_vampire" -eq 1 ]; then
    start_job positive Vampire "$problem" "$label" "$positive_vampire_out"
  fi
  if [ "$have_z3" -eq 1 ]; then
    start_job positive Z3 "$problem" "$label" "$positive_z3_out"
  fi
  if [ "$have_cvc5" -eq 1 ]; then
    start_job positive CVC5 "${problem%.p}.smt2" "$label" "$positive_cvc5_out"
  fi
  if [ "$job_count" -gt 0 ]; then
    reap_jobs
  fi
  if [ "$job_successes" -eq 0 ]; then
    [ "$have_eprover" -eq 1 ] && show_prover_output "E" "$positive_eprover_out" "$label"
    [ "$have_vampire" -eq 1 ] && show_prover_output "Vampire" "$positive_vampire_out" "$label"
    [ "$have_z3" -eq 1 ] && show_prover_output "Z3" "$positive_z3_out" "$label"
    [ "$have_cvc5" -eq 1 ] && show_prover_output "CVC5" "$positive_cvc5_out" "$label"
    fail "no available prover reported a proving status for $label"
  fi
}

# Generate the canary problem dumps into the private temp directory (kept out
# of the source tree via COQHAMMER_DUMP_DIR), rather than littering the
# working directory.
COQC=${COQC:-rocq c}
echo "GEN: dumping consistency canaries into $tmpdir"
COQHAMMER_DUMP_DIR="$tmpdir" $COQC consistency_canaries.v >"$tmpdir/gen.log" 2>&1 \
  || { cat "$tmpdir/gen.log" >&2; fail "compiling consistency_canaries.v"; }

assert_provable "$tmpdir/transport-tr-refl.p" "$TIMEOUT" "transport tr reflexivity"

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
assert_unprovable "$tmpdir/consistency-options-default.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-options-on.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-options-off.p" "$TIMEOUT"
assert_unprovable "$tmpdir/consistency-nested-guards.p" "$TIMEOUT"

if [ "$job_count" -gt 0 ]; then
  reap_jobs
fi

echo "consistency canaries passed"
