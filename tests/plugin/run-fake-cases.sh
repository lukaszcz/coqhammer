#!/usr/bin/env bash
# Runs each given case of fake_cases/ in its own rocq process, all of them at
# once, and keeps what each produced in <dir>/<case>/: out, the output of
# rocq c -test-mode, under which each Fail prints the message the command
# failed with; argv.log, the command lines the fakes of fakebin/ recorded;
# inputs/, the problems they were called on; state/, where they numbered
# their calls; and tmp/, its TMPDIR, where the plugin leaves its temporary
# files in debug mode.  The fakes must come first on PATH.
#
# A case names the canned output of each fake prover in header lines
#   (* fake-env: FAKE_<PROVER>_OUTPUT=<file> *)
# with <file> relative to the current directory; see fakebin/fake-prover for
# the variables.  A case fails when rocq c fails, and the run fails, naming
# the case, if any case does.
set -euo pipefail

dir=$1
shift
read -r -a coqc <<< "${COQC:-rocq c}"
here=$(pwd -P)

run_case() {
  local file=$1
  local name=${file##*/}
  name=${name%.v}
  local case_dir=$dir/$name
  local -a fake_env=()
  local assignment
  mkdir "$case_dir" "$case_dir/inputs" "$case_dir/state" "$case_dir/tmp"
  while IFS= read -r assignment; do
    if [[ ! $assignment =~ ^FAKE_[A-Z0-9_]+=[^[:space:]]+$ ]]; then
      echo "$file: malformed fake-env line: $assignment" > "$case_dir/out"
      return 1
    fi
    fake_env+=("${assignment%%=*}=$here/${assignment#*=}")
  done < <(sed -n 's/^(\* fake-env: \(.*\) \*)$/\1/p' "$file")
  env "${fake_env[@]}" \
    FAKE_ARGV_LOG="$case_dir/argv.log" \
    FAKE_STATE_DIR="$case_dir/state" \
    FAKE_INPUT_DIR="$case_dir/inputs" \
    TMPDIR="$case_dir/tmp" \
    "${coqc[@]}" -test-mode -o "$case_dir/$name.vo" "$file" > "$case_dir/out" 2>&1
}

declare -A pids=()
for file in "$@"; do
  run_case "$file" &
  pids[$file]=$!
done

failed=0
for file in "$@"; do
  if ! wait "${pids[$file]}"; then
    echo "fake-prover case $file FAILED"
    failed=1
  fi
done
exit "$failed"
