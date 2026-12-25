#!/usr/bin/env bash
# run-suite.sh TARGET...: makes the targets of the Makefile here in parallel and
# prints a line as each is finished, then the output of those that failed.
# SUITE_JOBS is how many run at once.  By default it is a quarter of the
# processors, as a hammer call runs up to eight provers.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

jobs=${SUITE_JOBS:-$(($(getconf _NPROCESSORS_ONLN) / 4))}
[ "$jobs" -ge 1 ] || jobs=1
log=$(mktemp "${TMPDIR:-/tmp}/coqhammer-suite.XXXXXX")
# The options of a make that runs this script are not for the one below.
unset MAKEFLAGS MFLAGS MAKELEVEL

# Reads the names of the finished targets and of what they depend on.
progress() {
  local target count=0 total=$# left=" $* "
  while read -r target; do
    [[ $left == *" $target "* ]] || continue
    count=$((count + 1))
    left=${left/ $target / }
    printf '[%d/%d] %d:%02d %s' "$count" "$total" $((SECONDS / 60)) $((SECONDS % 60)) "$target"
    if [ $((total - count)) -le "$jobs" ] && [ "$left" != " " ]; then
      printf '  (left:%s)' "${left% }"
    fi
    echo
  done
}

echo "Running $# tests, $jobs at a time"
if make -B -k --output-sync=target -j "$jobs" FINISHED='@echo $@ >&3' "$@" 3>&1 >"$log" 2>&1 | progress "$@"; then
  rm -f "$log"
else
  grep -B 40 '^make: \*\*\* \[' "$log" >&2 || cat "$log" >&2
  echo "FAILED; the output of all tests is in $log" >&2
  exit 1
fi
