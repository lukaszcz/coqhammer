#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Checks the output of `rocq c -test-mode spec_replay.v`.  Each lemma's
# output runs from its "spec_replay: begin <lemma>" marker to the next
# marker.  Under -test-mode, each Fail prints a line locating it, the line
# "The command has indeed failed with message:" and the message.
set -euo pipefail

all=$1
assert_context="spec_replay"
# shellcheck source=transl-assert-lib.sh
. "$(dirname "$0")/transl-assert-lib.sh"

make_scratch_dir

# Point the library's $out at the output of one lemma.
replay_section() {
  select_section "$all" "spec_replay: begin " "$1"
}

# Point $out at the lemma's output, and read its one "hammer_replay: <kind> "
# line (kind status, cleared, inversions, context, batches, batch or
# tactic), without the prefix, into the variable line.
read_line() {
  local lemma=$1
  local kind=$2
  local prefix="hammer_replay: $kind "
  replay_section "$lemma"
  read_unique_line "$lemma $kind line" "$prefix"
  line=${unique_line#"$prefix"}
}

# The items of the lemma's <kind> line, into the array items.
read_items() {
  read_line "$1" "$2"
  read -r -a items <<< "$line"
}

# The lemma's <kind> line reads exactly the expected text after its prefix:
# the status the replay accepted, the number of numbered batches of the
# attempt (batches), the winning batch (batch) or, where only one tactic of
# that batch closes the goal, the winning tactic.
require_value() {
  local lemma=$1
  local kind=$2
  local expected=$3
  replay_section "$lemma"
  require_exact_line "$lemma $kind line" "hammer_replay: $kind " \
    "hammer_replay: $kind $expected"
}

failed="The command has indeed failed with message:"

# The lemma's output, without the line that locates each Fail, is exactly
# the given lines.
require_output() {
  local lemma=$1
  shift
  local actual expected
  replay_section "$lemma"
  actual=$(grep -v '^File "\./spec_replay\.v", line ' "$out" || true)
  expected=$(printf '%s\n' "$@")
  [ "$actual" = "$expected" ] ||
    fail "$lemma (output:
$actual
expected:
$expected)"
}

# A name of the lemma's core did not resolve: the replay read the status of
# its file and then failed with the error <message>, before anything was
# cleared.
require_unresolved() {
  require_output "$1" "hammer_replay: status Theorem" "$failed" "Hammer error: $2"
}

# Every batch of the replay failed: no tactic won, and the replay failed
# with the message of a failed reconstruction, not with an error.
require_replay_failed() {
  local lemma=$1
  replay_section "$lemma"
  forbid_line "$lemma winning tactic" 'hammer_replay: tactic '
  read_unique_line "$lemma failure" "hammer_replay: reconstruction from "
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
  read_items "$lemma" inversions
  expected=$(printf '%s\n' "$@" | sort -u)
  actual=$( [ "${#items[@]}" -eq 0 ] || printf '%s\n' "${items[@]}" | sort -u)
  [ "$actual" = "$expected" ] ||
    fail "$lemma (inversion hints: ${items[*]}; expected: $*)"
}

# Print Assumptions after Qed found the lemma whose output $out points at.
require_print_assumptions() {
  if ! grep -Eqx 'Axioms:|Closed under the global context' "$out"; then
    fail "$1 (no Print Assumptions output after Qed)"
  fi
}

# The replay closed the goal: it accepted the SZS status of its file, the
# given one or else Theorem, it printed a winning batch and tactic, and Print
# Assumptions after Qed found the lemma.
require_replay_closed() {
  local lemma=$1
  require_value "$lemma" status "${2:-Theorem}"
  read_line "$lemma" batch
  read_line "$lemma" tactic
  require_print_assumptions "$lemma"
}

# The lemma closed, with the given status or else Theorem, and the inverted
# hypothesis was kept.
require_kept() {
  local lemma=$1
  local hyp=$2
  require_replay_closed "$lemma" "${3:-}"
  require_context "$lemma" keeps "$hyp"
}

# The negative control: the hypothesis was cleared and nothing closed.
require_unretained() {
  local lemma=$1
  local hyp=$2
  if ! clears "$lemma" "$hyp"; then
    fail "$lemma (hypothesis $hyp not proposed for clearing)"
  fi
  require_context "$lemma" drops "$hyp"
  require_replay_failed "$lemma"
}

# The text of the lemma in spec_replay.v, from its "Lemma <lemma>" line to the
# next Qed. or Abort.
lemma_text() {
  awk -v name="$1" '
    $1 == "Lemma" && $2 == name { inside = 1 }
    inside { print }
    inside && /^(Qed|Abort)\.$/ { exit }' "$(dirname "$0")/spec_replay.v"
}

# The statement of the lemma in spec_replay.v, its lines up to Proof.,
# without "Lemma <lemma>".
lemma_statement() {
  lemma_text "$1" | sed -n '1s/^Lemma [^ ]*//; 1,/^Proof\.$/p'
}

# The first intros line of the lemma in spec_replay.v.
lemma_intros() {
  lemma_text "$1" | grep -m1 '^  intros ' || true
}

# The inversion hints of the tactic of the lemma in spec_replay.v: the
# items of its option "inv:", up to the next option or the end of the
# tactic, one per line, sorted.
written_inversions() {
  lemma_text "$1" |
    sed -n '/^  .* inv: /{ s/.* inv: //; s/ [a-z_]*:.*//; s/\.$//; p; q; }' |
    tr ', ' '\n\n' | sed '/^$/d' | sort -u
}

# The tactic of the pasted lemma of spec_replay.v has the inversion hints
# that the replay of the lemma reported.  Which tactic of a batch wins may
# vary from run to run, so of the tactic only its "inv:" option is
# compared.
require_pasted_inversions() {
  local lemma=$1
  local pasted=$2
  local hints
  mapfile -t hints < <(written_inversions "$pasted")
  [ "${#hints[@]}" -gt 0 ] || fail "$pasted (no inv: in its tactic)"
  require_inversions "$lemma" "${hints[@]}"
}

# The pasted lemma of spec_replay.v states the lemma, with the same text up
# to Proof., and introduces as it does, with the same intros line.
require_states() {
  local lemma=$1
  local pasted=$2
  local statement
  statement=$(lemma_statement "$lemma")
  [ -n "$statement" ] || fail "$lemma (not found in spec_replay.v)"
  [ "$(lemma_statement "$pasted")" = "$statement" ] ||
    fail "$lemma (pasted lemma $pasted does not state $lemma)"
  [ "$(lemma_intros "$pasted")" = "$(lemma_intros "$lemma")" ] ||
    fail "$lemma (pasted lemma $pasted does not introduce as $lemma)"
}

# The axioms Print Assumptions listed in the output $out points at, one name
# per line; none when the lemma is closed under the global context.
printed_axioms() {
  awk '/^Axioms:$/ { inside = 1; next }
       inside && /^[^ ]/ { print $1 }' "$out"
}

# The axioms printed_axioms lists, on one line, or none.
axioms_line() {
  local axioms
  axioms=$(printed_axioms | paste -sd ' ' -)
  echo "${axioms:-none}"
}

# The lemma closed with Qed, and Print Assumptions listed no axiom outside
# the allowed set given: an axiom is allowed when its name, as Print
# Assumptions prints it, is one given.  The winning tactic of a replay can
# vary from run to run, and with it the axioms, so an allowed set is
# asserted, not a list.
require_assumptions_within() {
  local lemma=$1
  shift
  local axiom
  replay_section "$lemma"
  require_print_assumptions "$lemma"
  while IFS= read -r axiom; do
    [[ " $* " == *" $axiom "* ]] ||
      fail "$lemma (assumption $axiom outside the allowed set: ${*:-none})"
  done < <(printed_axioms)
}

# Prints the axioms Print Assumptions lists for each lemma given; nothing is
# asserted.
report_axioms() {
  local lemma
  for lemma in "$@"; do
    replay_section "$lemma"
    echo "spec_replay: recorded $lemma: axioms $(axioms_line)"
  done
}

# The number of numbered batches: the eight batches of the reconstruction;
# Reconstr is not loaded, so no legacy batch follows.
control_batches=8

require_kept g01_vampire h
require_kept g01_eprover h
require_kept g01_typing_only h
require_kept g05_vampire x
require_kept g05_vampire_contradictory x ContradictoryAxioms
require_kept g05_eprover_contradictory x ContradictoryAxioms
require_kept g07_vampire h
require_kept g07_eprover h
require_kept g01_z3 h
require_replay_closed g03_eprover
require_replay_closed p01_eprover
require_replay_closed p01_vampire
for lemma in p01_eprover p01_vampire p01_eprover_omission; do
  replay_section "$lemma"
  forbid_text "$lemma assumptions" "$(cat "$out")" eq_rect_eq
done
# The cores of p01 and g08 found with the outer typing guards of the inverses
# omitted.  g08, on fin, closes in the last batch, that of the "dep: on"
# tactics.
require_replay_closed p01_eprover_omission
require_replay_closed g08_eprover_omission
require_value g08_eprover_omission batch "$control_batches"

require_replay_closed owner_inverted
require_context owner_inverted keeps h drops u
require_replay_closed owner_unicode
require_context owner_unicode keeps δ drops u
require_replay_closed owner_local_def
require_context owner_local_def keeps d k drops u
require_replay_closed owner_applied_typing
require_context owner_applied_typing keeps f drops u
require_replay_closed owner_qualified_global
require_context owner_qualified_global drops shadowed
require_replay_closed owner_bare_hypothesis
require_context owner_bare_hypothesis keeps shadowed drops u
# Replays from cores of E and Vampire that cite a rule at a pattern or a
# local fact.  A rule gives the hint of its family, the ordinal stripped,
# and a local fact the hint of its family and the owners it names; each
# replay closes, as does the copy of it whose proof is the tactic one replay
# reported and which states the same lemma with the same intros, with no
# axiom for a goal over a predicate and at most eq_rect_eq for a goal over
# an indexed data family.  JMeq_eq is a theorem of the standard library
# proved from eq_rect_eq, and Print Assumptions never lists it.
require_replay_closed p01_rule
require_inversions p01_rule ev
require_context p01_rule keeps h
require_replay_closed g03_rule
require_inversions g03_rule vec
require_context g03_rule keeps v
require_replay_closed nodup_fact
require_inversions nodup_fact List.NoDup
require_context nodup_fact keeps h
require_replay_closed evenish_chain
require_inversions evenish_chain evenish
require_context evenish_chain keeps e h
for lemma in p01_rule p01_rule_pasted nodup_fact nodup_fact_pasted \
             hinv_equality hinv_equality_pasted evenish_chain \
             evenish_chain_pasted; do
  require_assumptions_within "$lemma"
done
for lemma in g03_rule g03_rule_pasted inversion_ordinal; do
  require_assumptions_within "$lemma" Eqdep.Eq_rect_eq.eq_rect_eq
done
for lemma in p01_rule g03_rule nodup_fact hinv_equality evenish_chain; do
  require_states "$lemma" "${lemma}_pasted"
  require_pasted_inversions "$lemma" "${lemma}_pasted"
done
report_axioms g03_rule g03_rule_pasted
# The rule of g03's core with an unrelated local u added: v is kept, u
# cleared.
require_replay_closed inversion_ordinal
require_inversions inversion_ordinal vec
require_context inversion_ordinal keeps v drops u
# The fact of h consulted the equality e, which neither the goal nor the
# type of h mentions: both owners are kept, and u alone is cleared.
require_replay_closed hinv_equality
require_value hinv_equality inversions ev
require_value hinv_equality cleared u
require_value hinv_equality context "k m e h"
# A local fact in a mutual block hints its family, then the rest of the
# block in the order of its declaration.
require_replay_closed hinv_evn
require_value hinv_evn inversions "chain_defs.evn chain_defs.odd"
require_replay_closed hinv_odd
require_value hinv_odd inversions "chain_defs.odd chain_defs.evn"
require_replay_closed hinv_ta
require_value hinv_ta inversions "chain_defs.ta chain_defs.tb chain_defs.tc"

# The batch count of every attempt.
for lemma in g01_vampire g01_eprover g01_typing_only g05_vampire \
             g05_vampire_contradictory g05_eprover_contradictory g07_vampire \
             g07_eprover g03_eprover p01_eprover p01_vampire \
             p01_eprover_omission g08_eprover_omission owner_inverted \
             owner_unicode owner_local_def owner_applied_typing \
             owner_qualified_global owner_bare_hypothesis p01_rule g03_rule \
             inversion_ordinal hinv_evn hinv_odd hinv_ta nodup_fact \
             hinv_equality evenish_chain eqb_vec \
             g01_vampire_unretained g01_eprover_unretained \
             g05_vampire_unretained g05_vampire_contradictory_unretained \
             g05_eprover_contradictory_unretained g07_vampire_unretained \
             g07_eprover_unretained owner_unicode_unretained g01_z3 \
             g01_z3_unretained ev_hidden ev_sixteen; do
  require_value "$lemma" batches "$control_batches"
done

# ev_sixteen closes in the last batch, that of the "dep: on" tactics.
# eqb_vec, whose hint vec is an indexed data family, closes in the first
# general batch, second, with a tactic that is the only one of that batch
# that closes it, and that tells that batch from the last general one,
# which closes it too.  No batch closes ev_hidden, whose hypothesis no
# tactic inverts.
require_replay_closed ev_sixteen
require_value ev_sixteen batch "$control_batches"
require_replay_closed eqb_vec
require_value eqb_vec batch 2
require_value eqb_vec tactic "hauto brefl: on inv: vec"
require_replay_failed ev_hidden

require_output replay_errors \
  "$failed" "Hammer error: No accepted SZS status (Theorem or ContradictoryAxioms) in cores/g05-eprover.timeout.out." \
  "$failed" "Hammer error: Unknown ATP output format spass; expected one of: vampire, eprover, z3, cvc4." \
  "$failed" "Hammer error: ATP output file cores/missing.out does not exist."

# shellcheck disable=SC2016
require_unresolved unresolved_bare 'ATP premise foo$bar not found in the environment.'
require_unresolved unresolved_inversion 'ATP premise no.such not found in the environment.'
require_unresolved inversion_not_inductive 'ATP premise Nat.add is not an inductive type.'
require_unresolved unresolved_hinv 'ATP premise no.such not found in the environment.'

require_unretained g01_vampire_unretained h
require_unretained g01_eprover_unretained h
require_unretained g01_z3_unretained h
require_unretained g05_vampire_unretained x
require_unretained g05_vampire_contradictory_unretained x
require_unretained g05_eprover_contradictory_unretained x
require_unretained g07_vampire_unretained h
require_unretained g07_eprover_unretained h
require_unretained owner_unicode_unretained δ
