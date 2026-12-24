#!/usr/bin/env bash
# limit.sh keeps the status of its command, and leaves none of its processes at
# the limit or after an interrupt.
set -u
limit=$(dirname "$0")/../tools/limit.sh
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

echo "test_limit: ok"
