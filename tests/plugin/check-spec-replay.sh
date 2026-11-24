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

# The items of the lemma's one "hammer_replay: <kind> " line (kind status,
# cleared, inversions or context), into the array items.  The line is read in
# this shell, not in a command substitution, so that a missing or repeated
# line fails the check.
read_items() {
  local lemma=$1
  local kind=$2
  local prefix="hammer_replay: $kind "
  local line
  get_unique_line "$lemma $kind line" "$prefix" > "$line_file"
  IFS= read -r line < "$line_file"
  read -r -a items <<< "${line#"$prefix"}"
}

# Whether the lemma's <kind> line lists the item.
lists() {
  local lemma=$1
  local kind=$2
  local item=$3
  read_items "$lemma" "$kind"
  [[ " ${items[*]} " == *" $item "* ]]
}

# Whether the lemma's cleared line names the hypothesis.
clears() {
  lists "$1" cleared "$2"
}

# The named context the tactics of the lemma ran on, after clearing, holds
# each hypothesis listed after "keeps" and none of those listed after
# "drops".
require_context() {
  local lemma=$1
  shift
  local mode=
  local hyp
  section "$lemma"
  for hyp in "$@"; do
    case $hyp in
      keeps|drops) mode=$hyp ;;
      *)
        [ -n "$mode" ] || fail "$lemma (require_context: keeps or drops expected before $hyp)"
        if lists "$lemma" context "$hyp"; then
          [ "$mode" = keeps ] || fail "$lemma (hypothesis $hyp not cleared)"
        else
          [ "$mode" = drops ] || fail "$lemma (hypothesis $hyp cleared)"
        fi ;;
    esac
  done
}

# The lemma's inversion hints are exactly the given inductive types.
require_inversions() {
  local lemma=$1
  shift
  local expected actual
  section "$lemma"
  read_items "$lemma" inversions
  expected=$(printf '%s\n' "$@" | sort -u)
  actual=$( [ "${#items[@]}" -eq 0 ] || printf '%s\n' "${items[@]}" | sort -u)
  [ "$actual" = "$expected" ] ||
    fail "$lemma (inversion hints: ${items[*]}; expected: $*)"
}

# The replay accepted the given SZS status of its file.
require_status() {
  local lemma=$1
  local status=$2
  section "$lemma"
  read_items "$lemma" status
  [ "${items[*]}" = "$status" ] ||
    fail "$lemma (status: ${items[*]}; expected: $status)"
}

# The replay closed the goal: it accepted the SZS status of its file, the
# given one or else Theorem, it printed a winning batch and tactic, and Print
# Assumptions after Qed found the lemma.
require_closed() {
  local lemma=$1
  local status=${2:-Theorem}
  require_status "$lemma" "$status"
  get_unique_line "$lemma winning batch" 'hammer_replay: batch ' > /dev/null
  get_unique_line "$lemma winning tactic" 'hammer_replay: tactic ' > /dev/null
  if ! grep -Eqx 'Axioms:|Closed under the global context' "$out"; then
    fail "$lemma (no Print Assumptions output after Qed)"
  fi
}

# The lemma closed, with the given status or else Theorem, and the inverted
# hypothesis was kept.
require_kept() {
  local lemma=$1
  local hyp=$2
  require_closed "$lemma" "${3:-}"
  require_context "$lemma" keeps "$hyp"
}

# The negative control: the hypothesis was cleared and nothing closed.
require_unretained() {
  local lemma=$1
  local hyp=$2
  section "$lemma"
  if ! clears "$lemma" "$hyp"; then
    fail "$lemma (hypothesis $hyp not proposed for clearing)"
  fi
  require_context "$lemma" drops "$hyp"
  forbid_line "$lemma winning tactic" 'hammer_replay: tactic '
}

require_kept g01_vampire h
require_kept g01_eprover h
require_kept g01_typing_only h
require_kept g05_vampire x
require_kept g05_vampire_contradictory x ContradictoryAxioms
require_kept g05_eprover_contradictory x ContradictoryAxioms
require_kept g07_vampire h
require_kept g07_eprover h
require_closed g03_eprover
require_closed p01_eprover
require_closed p01_vampire
for lemma in p01_eprover p01_vampire; do
  section "$lemma"
  forbid_text "$lemma assumptions" "$(cat "$out")" eq_rect_eq
done

require_closed owner_inverted
require_context owner_inverted keeps h drops u
require_closed owner_unicode
require_context owner_unicode keeps δ drops u
require_closed owner_local_def
require_context owner_local_def keeps d k drops u
require_closed owner_qualified_global
require_context owner_qualified_global drops shadowed
require_closed owner_bare_hypothesis
require_context owner_bare_hypothesis keeps shadowed drops u
require_closed inversion_ordinal
require_inversions inversion_ordinal packet
require_context inversion_ordinal keeps h drops u
require_closed hinv_equality
require_inversions hinv_equality packet
require_context hinv_equality keeps h e drops u

section replay_errors
forbid_line "replay_errors reconstruction" 'hammer_replay: '

require_unretained g01_vampire_unretained h
require_unretained g01_eprover_unretained h
require_unretained g05_vampire_unretained x
require_unretained g05_vampire_contradictory_unretained x
require_unretained g05_eprover_contradictory_unretained x
require_unretained g07_vampire_unretained h
require_unretained g07_eprover_unretained h
require_unretained owner_unicode_unretained δ
