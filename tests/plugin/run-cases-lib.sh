# shellcheck shell=bash
# Shared by the runners that compile several cases, each in a rocq process of
# its own.

# Runs "<function> <item>" for each <item>, all of them at once, each in a
# subshell of its own, and waits for all of them.  Prints "<label> <item>
# FAILED" for each that fails, and fails if any does.
run_each_at_once() {
  local label=$1
  local function=$2
  shift 2
  local item
  local failed=0
  local -A pids=()
  for item in "$@"; do
    "$function" "$item" &
    pids[$item]=$!
  done
  for item in "$@"; do
    if ! wait "${pids[$item]}"; then
      echo "$label $item FAILED"
      failed=1
    fi
  done
  return "$failed"
}
