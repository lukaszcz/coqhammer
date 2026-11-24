#!/usr/bin/env bash
# Checks the output of `rocq c spec_replay.v`.  Each lemma's output runs from
# its "spec_replay: begin <lemma>" marker to the next marker.
set -euo pipefail

all=$1
assert_context="spec_replay"
. "$(dirname "$0")/transl-assert-lib.sh"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
section_file=$tmp/section
line_file=$tmp/line
cleared_prefix='hammer_replay: cleared '

# Point the library's $out at the output of one lemma.
section() {
  local lemma=$1
  local markers
  markers=$(grep -Fxc "spec_replay: begin $lemma" "$all" || true)
  [ "$markers" -eq 1 ] || fail "$lemma (expected one begin marker; found $markers)"
  awk -v start="spec_replay: begin $lemma" '
    $0 == start { inside = 1; next }
    index($0, "spec_replay: begin ") == 1 { inside = 0 }
    inside' "$all" > "$section_file"
  out=$section_file
}

# Whether the lemma's cleared line names the hypothesis.  The line is read
# in this shell, not in a command substitution, so that a missing or repeated
# cleared line fails the check.
clears() {
  local lemma=$1
  local hyp=$2
  local line
  get_unique_line "$lemma cleared hypotheses" "$cleared_prefix" > "$line_file"
  IFS= read -r line < "$line_file"
  [[ " ${line#"$cleared_prefix"} " == *" $hyp "* ]]
}

# The replay closed the goal: a winning batch and tactic, and Print
# Assumptions after Qed found the lemma.
require_closed() {
  local lemma=$1
  section "$lemma"
  get_unique_line "$lemma winning batch" 'hammer_replay: batch ' > /dev/null
  get_unique_line "$lemma winning tactic" 'hammer_replay: tactic ' > /dev/null
  if ! grep -Eqx 'Axioms:|Closed under the global context' "$out"; then
    fail "$lemma (no Print Assumptions output after Qed)"
  fi
}

# The lemma closed and the inverted hypothesis was kept.
require_kept() {
  local lemma=$1
  local hyp=$2
  require_closed "$lemma"
  if clears "$lemma" "$hyp"; then
    fail "$lemma (hypothesis $hyp cleared)"
  fi
}

# The negative control: the hypothesis was cleared and nothing closed.
require_unretained() {
  local lemma=$1
  local hyp=$2
  section "$lemma"
  if ! clears "$lemma" "$hyp"; then
    fail "$lemma (hypothesis $hyp not cleared)"
  fi
  forbid_line "$lemma winning tactic" 'hammer_replay: tactic '
}

require_kept g01_vampire h
require_kept g01_eprover h
require_kept g01_typing_only h
require_kept g05_vampire x
require_kept g05_eprover x
require_kept g07_vampire h
require_kept g07_eprover h
require_closed g03_eprover
require_closed p01_eprover
require_closed p01_vampire
for lemma in p01_eprover p01_vampire; do
  section "$lemma"
  forbid_text "$lemma assumptions" "$(cat "$out")" eq_rect_eq
done

section replay_errors
forbid_line "replay_errors reconstruction" 'hammer_replay: '

require_unretained g01_vampire_unretained h
require_unretained g01_eprover_unretained h
require_unretained g05_vampire_unretained x
require_unretained g05_eprover_unretained x
require_unretained g07_vampire_unretained h
require_unretained g07_eprover_unretained h
