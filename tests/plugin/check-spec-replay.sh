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

# The lemma's winning tactic is one of the batch of "dep: on" tactics.
require_dep_tactic() {
  local lemma=$1
  read_line "$lemma" tactic
  [[ $line == *"dep: on"* ]] ||
    fail "$lemma (winning tactic $line is not a dep: on tactic)"
}

# The lemma's winning tactic begins with <prefix>, the directed steps of the
# directed batch.
require_tactic_prefix() {
  local lemma=$1
  local prefix=$2
  read_line "$lemma" tactic
  [[ $line == "$prefix"* ]] ||
    fail "$lemma (winning tactic $line does not begin with: $prefix)"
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

# The replay closed the goal: it accepted the SZS status of its file, the
# given one or else Theorem, it printed a winning batch and tactic, and Print
# Assumptions after Qed found the lemma.
require_replay_closed() {
  local lemma=$1
  require_value "$lemma" status "${2:-Theorem}"
  read_line "$lemma" batch
  read_line "$lemma" tactic
  if ! grep -Eqx 'Axioms:|Closed under the global context' "$out"; then
    fail "$lemma (no Print Assumptions output after Qed)"
  fi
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

# The lemma closed in the batch its control closed in.
require_batch_of() {
  read_line "$2" batch
  require_value "$1" batch "$line"
}

# The text of the lemma in spec_replay.v, from its "Lemma <lemma>" line to the
# next Qed. or Abort.
lemma_text() {
  awk -v name="$1" '
    $1 == "Lemma" && $2 == name { inside = 1 }
    inside { print }
    inside && /^(Qed|Abort)\.$/ { exit }' "$(dirname "$0")/spec_replay.v"
}

# The statement of the lemma text on stdin, its lines up to Proof., without
# "Lemma <lemma>".
lemma_statement() {
  sed -n '1s/^Lemma [^ ]*//; 1,/^Proof\.$/p'
}

# The winning tactic of the lemma, pasted into a fresh proof, closed it: each
# given pasted lemma of spec_replay.v states the lemma, with the same text up
# to Proof., and introduces as it does, and the tactic is the proof of one of
# them, which closed when the file compiled.
require_pasted() {
  local lemma=$1
  shift
  local statement intros pasted text found=
  statement=$(lemma_text "$lemma" | lemma_statement)
  intros=$(lemma_text "$lemma" | grep -m1 '^  intros ' || true)
  read_line "$lemma" tactic
  for pasted in "$@"; do
    text=$(lemma_text "$pasted")
    [ "$(lemma_statement <<< "$text")" = "$statement" ] ||
      fail "$lemma (pasted lemma $pasted does not state $lemma)"
    if [ "$text" = "$(printf 'Lemma %s%s\n%s\n  %s.\nQed.' "$pasted" "$statement" "$intros" "$line")" ]; then
      found=$pasted
    fi
  done
  [ -n "$found" ] ||
    fail "$lemma (winning tactic $line is the proof of none of the pasted lemmas: $*)"
}

# Prints the lemma's winning batch and tactic and the axioms Print
# Assumptions lists, for the comparison of the arms; nothing is asserted.
report_arm() {
  local lemma=$1
  local batch axioms
  read_line "$lemma" batch
  batch=$line
  read_line "$lemma" tactic
  axioms=$(awk '/^Axioms:$/ { inside = 1; next }
                inside && /^[^ ]/ { printf "%s%s", sep, $1; sep = " " }' "$out")
  echo "spec_replay: recorded $lemma: batch $batch; tactic $line; axioms ${axioms:-none}"
}

# The number of numbered batches with both options off: the eight batches
# of the reconstruction; Reconstr is not loaded, so no legacy batch follows.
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
for lemma in p01_eprover p01_vampire p01_eprover_dep_routing p01_vampire_dep_routing \
             p01_eprover_omission; do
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
require_replay_closed inversion_ordinal
require_inversions inversion_ordinal packet
require_context inversion_ordinal keeps h drops u
require_replay_closed hinv_equality
require_inversions hinv_equality packet
require_context hinv_equality keeps h e drops u
# A local fact in a mutual block hints its family, then the rest of the
# block in the order of its declaration.
require_replay_closed hinv_evn
require_value hinv_evn inversions "chain_defs.evn chain_defs.odd"
require_replay_closed hinv_odd
require_value hinv_odd inversions "chain_defs.odd chain_defs.evn"
require_replay_closed hinv_ta
require_value hinv_ta inversions "chain_defs.ta chain_defs.tb chain_defs.tc"

# Both options off: the batch count of every attempt.
for lemma in g01_vampire g01_eprover g01_typing_only g05_vampire \
             g05_vampire_contradictory g05_eprover_contradictory g07_vampire \
             g07_eprover g03_eprover p01_eprover p01_vampire \
             p01_eprover_omission g08_eprover_omission owner_inverted \
             owner_unicode owner_local_def owner_applied_typing \
             owner_qualified_global owner_bare_hypothesis inversion_ordinal \
             hinv_equality hinv_evn hinv_odd hinv_ta eqb_vec \
             g01_vampire_unretained g01_eprover_unretained \
             g05_vampire_unretained g05_vampire_contradictory_unretained \
             g05_eprover_contradictory_unretained g07_vampire_unretained \
             g07_eprover_unretained owner_unicode_unretained g01_z3 \
             g01_z3_unretained ev_hidden; do
  require_value "$lemma" batches "$control_batches"
done

# DepRouting.  Without a hint that needs dependent elimination, the batch
# count and the winning batch are those of the control, g01_typing_only
# closing after two failed batches and ev_sixteen in the last batch, that of
# the "dep: on" tactics.  With such a hint, that batch runs second: pinned
# closes in it, and eqb_vec (vec), which closes in the first general batch,
# second with the option off, closes in that batch third, after the moved
# one.  Its tactic is the only one of that batch that closes it, and it
# tells that batch from the last general one, which closes it too.
require_replay_closed g03_eprover_dep_routing
require_replay_closed ev_sixteen
require_value ev_sixteen batches "$control_batches"
require_value ev_sixteen batch "$control_batches"
for lemma in p01_eprover p01_vampire g01_typing_only ev_sixteen; do
  require_replay_closed "${lemma}_dep_routing"
  require_value "${lemma}_dep_routing" batches "$control_batches"
  require_batch_of "${lemma}_dep_routing" "$lemma"
done
require_replay_closed eqb_vec
first_general_tactic="hauto brefl: on inv: vec"
require_value eqb_vec batch 2
require_value eqb_vec tactic "$first_general_tactic"
require_replay_closed eqb_vec_dep_routing
require_value eqb_vec_dep_routing batches "$control_batches"
require_value eqb_vec_dep_routing batch 3
require_value eqb_vec_dep_routing tactic "$first_general_tactic"
require_replay_closed pinned_dep_routing
require_value pinned_dep_routing batches "$control_batches"
require_value pinned_dep_routing batch 2
require_dep_tactic pinned_dep_routing

# DirectedInversion.  One directed hypothesis to three add the directed
# batch; none, or four, leave the batches as they are, as does a directed
# hypothesis that clearing removed.  g03 closes in the directed batch, after
# sdepinvert v; which tactic of the batch wins varies from run to run.
require_kept g05_vampire_directed x
require_value g05_vampire_directed batches $((control_batches + 1))
require_replay_closed g03_eprover_directed
require_value g03_eprover_directed batches $((control_batches + 1))
require_value g03_eprover_directed batch 2
require_tactic_prefix g03_eprover_directed "sdepinvert v; "
for lemma in owner_qualified_global_directed g01_typing_only_directed \
             hinv_four_directed; do
  require_replay_closed "$lemma"
  require_value "$lemma" batches "$control_batches"
done
require_replay_closed hinv_three_directed
require_value hinv_three_directed batches $((control_batches + 1))
require_unretained g05_vampire_directed_unretained x
require_value g05_vampire_directed_unretained batches "$control_batches"

# pinned closes in the directed batch, second, after sdepinvert x, and the
# reported tactic is the proof of one of the fresh copies of pinned_directed
# pasted into spec_replay.v, which closed when the file compiled.
require_replay_closed pinned_directed
require_value pinned_directed batches $((control_batches + 1))
require_value pinned_directed batch 2
require_tactic_prefix pinned_directed "sdepinvert x; "
require_pasted pinned_directed pinned_pasted_hauto pinned_pasted_qauto \
  pinned_pasted_hfcrush pinned_pasted_hauto_lq

# The directed step sinvert: no batch closes ev_hidden, whose hypothesis no
# tactic inverts, and the directed batch, second, closes it after sinvert h.
require_replay_failed ev_hidden
require_replay_closed ev_hidden_directed
require_value ev_hidden_directed batches $((control_batches + 1))
require_value ev_hidden_directed batch 2
require_tactic_prefix ev_hidden_directed "sinvert h; "
require_pasted ev_hidden_directed ev_hidden_pasted_hauto ev_hidden_pasted_qauto \
  ev_hidden_pasted_hfcrush ev_hidden_pasted_hauto_lq

# Both options: the directed batch is second, where g03 closes after
# sdepinvert v, and the moved batch of "dep: on" tactics third, where
# ev_sixteen_both closes after the directed batch failed.
for lemma in g03_eprover_both ev_sixteen_both; do
  require_replay_closed "$lemma"
  require_value "$lemma" batches $((control_batches + 1))
done
require_value g03_eprover_both batch 2
require_tactic_prefix g03_eprover_both "sdepinvert v; "
require_value ev_sixteen_both batch 3
require_dep_tactic ev_sixteen_both

for lemma in g03_eprover g03_eprover_dep_routing g03_eprover_directed \
             g05_vampire g05_vampire_directed pinned_dep_routing pinned_directed; do
  report_arm "$lemma"
done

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
