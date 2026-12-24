#!/usr/bin/env bash
# Usage: limit.sh SECONDS COMMAND [ARG ...]
#
# Run COMMAND for at most SECONDS, and stop it together with the processes it
# started at the limit or when this script is interrupted: with TERM, and with
# KILL those still there 10 s later.  timeout runs COMMAND in a process group of
# its own, which a Ctrl-C does not reach, hence the trap.
limit=$1
shift
timeout -k 10 "$limit" "$@" &
pid=$!
trap 'kill $pid; wait $pid; exit 130' HUP INT TERM
wait $pid
status=$?
case $status in
  # 124 is the limit; 137 is KILL, sent at the limit or, before it, by the
  # system when it is out of memory.
  124|137) echo "limit.sh: stopped after $SECONDS s, limit $limit s: $*" >&2 ;;
esac
exit $status
