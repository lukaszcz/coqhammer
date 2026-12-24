#!/usr/bin/env bash
# limit.sh keeps the status of its command, and leaves none of its processes at
# the limit or after an interrupt.  The Makefile gives a file time for each goal.
set -u
eval_dir=$(cd "$(dirname "$0")/.." && pwd)
limit=$eval_dir/tools/limit.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

fail() { echo "test_limit: $*" >&2; exit 1; }

# A command with a child, which both write their process ids.
command="echo \$\$ >> $tmp/pids; sleep 60 & echo \$! >> $tmp/pids; wait"

expect_stopped() {
  [ "$(wc -l < "$tmp/pids")" -eq 2 ] || fail "$1: the command did not start"
  while read -r pid; do
    # A killed process may still be waiting to be reaped.
    case "$(ps -o stat= -p "$pid")" in ''|Z*) ;; *) fail "$1: $pid is still running" ;; esac
  done < "$tmp/pids"
  rm "$tmp/pids"
}

"$limit" 60 sh -c 'exit 7'
[ $? -eq 7 ] || fail "the status of the command is lost"

"$limit" 1 sh -c "$command" 2> "$tmp/err"
[ $? -eq 124 ] || fail "no status 124 at the limit"
grep -q "limit 1 s: sh -c" "$tmp/err" || fail "no report of the limit"
expect_stopped "limit"

# As Ctrl-C in a terminal, which reaches the script but not the command.
timeout --foreground -s INT 1 "$limit" 60 sh -c "$command"
expect_stopped "interrupt"

mkdir "$tmp/problems"
printf '  hammer_hook "a" "g%d".\n' 1 2 > "$tmp/problems/a.v"
expect_seconds() {
  local seconds=$1
  shift
  (cd "$tmp" && make -n -f "$eval_dir/Makefile" "$@") | grep -q "limit.sh $seconds rocq c" ||
    fail "make $*: the limit is not $seconds s"
}
unset COMPILE_TIMEOUT
expect_seconds 600 check
expect_seconds 720 atp
expect_seconds 5200 reconstr
expect_seconds 7 reconstr COMPILE_TIMEOUT=7

echo "test_limit: ok"
