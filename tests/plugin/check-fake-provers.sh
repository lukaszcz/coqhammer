#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Checks the runs of the cases of fake_cases/, kept by run-fake-cases.sh in
# the given directory: one subdirectory per case, holding the output of
# rocq c (out), the command lines the fakes recorded (argv.log) and the
# problems the fake provers were called on (inputs/<prover>-<call>.p).
# Each lemma's output runs from its "fake_provers: begin <lemma>" marker to
# the next marker.  A case that closes a goal has compiled with Qed, which
# run-fake-cases.sh requires.  The cases run under -test-mode, so each Fail
# prints the message the command failed with.
set -euo pipefail

dir=$1
here=$(dirname "$0")
assert_context="fake_provers"
# shellcheck source=transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

make_scratch_dir

# Point the library's $out at the output of one lemma of a case.
case_section() {
  local case=$1
  local lemma=$2
  select_section "$dir/$case/out" "fake_provers: begin " "$lemma"
}

# The lines of a record as prn_atp_info prints them, one per argument.
record_lines() {
  printf '%s\n' "$@"
}

# The record printed right after the line <after> of the lemma's output: the
# lines beginning with "- " that follow it.
record_after() {
  local label=$1
  local after=$2
  get_unique_line "$label" "$after" > /dev/null
  awk -v after="$after" '
    found && index($0, "- ") != 1 { exit }
    found { print }
    $0 == after { found = 1 }' "$out"
}

# The record printed right after <after> is <expected>.
require_record() {
  local label=$1
  local after=$2
  local expected=$3
  local actual
  actual=$(record_after "$label" "$after")
  [ "$actual" = "$expected" ] ||
    fail "$label (record after \"$after\":
$actual
expected:
$expected)"
}

# The lemma's goal went to <prover> (as the plugin names it), which
# succeeded with the record <expected>, and was reconstructed from it.
require_hammer_closed() {
  local case=$1
  local lemma=$2
  local prover=$3
  local expected=$4
  case_section "$case" "$lemma"
  forbid_line "$lemma prover error" "Error running "
  require_record "$lemma" "$prover succeeded" "$expected"
  get_unique_line "$lemma reconstruction" "Reconstructing the proof..." > /dev/null
  get_unique_line "$lemma winning tactic" "Tactic " > /dev/null
}

# The status gate refused the output of <prover>: the prover failed, and
# nothing was reconstructed.
require_refused() {
  local case=$1
  local lemma=$2
  local prover=$3
  case_section "$case" "$lemma"
  forbid_line "$lemma prover error" "Error running "
  get_unique_line "$lemma prover failure" "$prover failed" > /dev/null
  forbid_line "$lemma prover success" "$prover succeeded"
  forbid_line "$lemma reconstruction" "Reconstructing the proof..."
}

# A substitute output carries <status> and, apart from its status line, the
# records of <source> unchanged.
require_substitute() {
  local file=$1
  local source=$2
  local status=$3
  out=$here/$file
  get_unique_line "$file status" "% SZS status $status" > /dev/null
  cmp -s <(grep -v '^% SZS status ' "$here/$file") \
         <(grep -v '^% SZS status ' "$here/$source") ||
    fail "$file (records differ from those of $source)"
}

# The argv log of the case shows exactly <count> calls of <prover>, besides
# its version query.
require_calls() {
  local case=$1
  local prover=$2
  local count=$3
  local log=$dir/$case/argv.log
  local calls
  [ -f "$log" ] || fail "$case (no argv log)"
  calls=$(awk -v p="$prover" '$1 == p && $0 != p " --version"' "$log" | wc -l)
  [ "$calls" -eq "$count" ] ||
    fail "$case (calls of $prover in argv.log: $calls; expected: $count)"
}

# The proof the lemma's output proposes in place of hammer, which names the
# premises reconstruction was given: the indented lines that follow the
# header, one per sentence (a clear of hypotheses, then the tactic), with the
# indentation stripped and joined by single blanks.
proposed_tactic() {
  local label=$1
  get_unique_line "$label" "Replace the hammer tactic with:" > /dev/null
  awk 'found && !/^[[:space:]]/ { exit }
       found { sub(/^[[:space:]]+/, ""); printf "%s%s", sep, $0; sep = " " }
       $0 == "Replace the hammer tactic with:" { found = 1 }
       END { print "" }' "$out"
}

# The saved problem <name> (<prover>-<call>) of a case.
input() {
  local case=$1
  local name=$2
  local file=$dir/$case/inputs/$name.p
  [ -s "$file" ] || fail "$case (input $name.p not saved)"
  printf '%s\n' "$file"
}

axiom_count() {
  grep -c "^fof('[^']*', axiom, " "$1" || true
}

# The proof search of g01 and g05, as each prover reported it.
g01_record=$(record_lines \
  "- inversions: spec_defs.packet" \
  "- status: Theorem" \
  "- owners: n, h" \
  "- inversion premises: spec_defs.packet")

g05_core=(
  "- inversions: spec_defs.fin"
  "- status: ContradictoryAxioms"
  "- owners: x, Init.Datatypes.O"
  "- inversion premises: spec_defs.fin")
g05_eprover_record=$(record_lines "${g05_core[@]}")

g05_vampire_record=$(record_lines \
  "- dependencies: ZArith.Znat.Nat2Z.inj_0" \
  "- definitions: BinNums.IntDef.Z.of_nat, Init.Nat.succ, Init.Nat.zero, micromega.ZifyInst.Op_O, BinNums.IntDef.Z.of_N" \
  "- inversions: spec_defs.fin" \
  "- status: ContradictoryAxioms" \
  "- owners: BinNums.IntDef.Z.of_nat, Init.Nat.succ, Init.Nat.zero, ZArith.Znat.Nat2Z.inj_0, micromega.ZifyInst.Op_O, x, BinNums.IntDef.Z.of_N" \
  "- inversion premises: spec_defs.fin")

# The core of cores/g05-vampire.padded.out: that of g05-vampire.out, which
# needs no lemma, and two lemmas.
padding=(Stdlib.Arith.PeanoNat.Nat.add_0_r Stdlib.Arith.PeanoNat.Nat.add_comm)
padded_record=$(record_lines \
  "- dependencies: Arith.PeanoNat.Nat.add_0_r, Arith.PeanoNat.Nat.add_comm" \
  "- inversions: spec_defs.fin" \
  "- status: Theorem" \
  "- owners: Arith.PeanoNat.Nat.add_0_r, Arith.PeanoNat.Nat.add_comm, x, Init.Datatypes.O" \
  "- inversion premises: spec_defs.fin")

require_hammer_closed theorem vampire_theorem Vampire "$g01_record"
require_hammer_closed theorem eprover_theorem EProver "$g01_record"
require_calls theorem vampire 1
require_calls theorem eprover 1

require_hammer_closed contradictory vampire_contradictory Vampire "$g05_vampire_record"
require_hammer_closed contradictory eprover_contradictory EProver "$g05_eprover_record"
require_calls contradictory vampire 1
require_calls contradictory eprover 1

for status in Timeout GaveUp; do
  case=${status,,}
  require_substitute "cores/g05-vampire.$case.out" cores/g05-vampire.contradictory.out "$status"
  require_substitute "cores/g05-eprover.$case.out" cores/g05-eprover.contradictory.out "$status"
  require_refused "$case" "vampire_$case" Vampire
  require_refused "$case" "eprover_$case" EProver
  require_calls "$case" vampire 1
  require_calls "$case" eprover 1
done

# Minimization: the proof search and one minimization call, on problems that
# differ.  The minimized problem, written from the first record, is smaller
# and still holds the two lemmas of that record.
require_minimization_inputs() {
  local case=$1
  local first second lemma
  require_calls "$case" vampire 2
  first=$(input "$case" vampire-1)
  second=$(input "$case" vampire-2)
  ! cmp -s "$first" "$second" ||
    fail "$case (the minimization problem is the problem of the proof search)"
  [ "$(axiom_count "$second")" -lt "$(axiom_count "$first")" ] ||
    fail "$case (minimization problem: $(axiom_count "$second") axioms; proof search: $(axiom_count "$first"))"
  out=$second
  for lemma in "${padding[@]}"; do
    require_line "$case minimization problem" "fof('$lemma', axiom, "
  done
}

# An accepted step replaces the whole record: reconstruction receives the
# record of the minimization call, with its status and its core alone.
require_minimization_inputs minimize_accepted
require_hammer_closed minimize_accepted minimize_accepted Vampire "$padded_record"
require_record minimize_accepted "Minimization succeeded" "$(record_lines "${g05_core[@]}")"
tactic=$(proposed_tactic "minimize_accepted tactic")
forbid_text "minimize_accepted tactic" "$tactic" "use: "

# A step that finds nothing returns the record it started from intact.
require_minimization_inputs minimize_fallback
require_hammer_closed minimize_fallback minimize_fallback Vampire "$padded_record"
get_unique_line "minimize_fallback minimization" "Minimization failed" > /dev/null
require_record minimize_fallback "Minimization failed" "$padded_record"
tactic=$(proposed_tactic "minimize_fallback tactic")
require_text "minimize_fallback tactic" "$tactic" \
  "use: PeanoNat.Nat.add_0_r, PeanoNat.Nat.add_comm "

# CVC4 is given its time limit, ATPLimit 3, in milliseconds, under htimeout
# with a second more, and the problem the plugin wrote.
require_hammer_closed cvc4_limit cvc4_limit CVC4 "$g01_record"
problem_line=$(get_unique_line "cvc4_limit problem" "Writing translated problem to file '")
problem=${problem_line#"Writing translated problem to file '"}
problem=${problem%"'..."}
require_calls cvc4_limit cvc4 1
saved=$(input cvc4_limit cvc4-1)
cmp -s "$problem" "$saved" ||
  fail "cvc4_limit (CVC4 was not called on the problem the plugin wrote)"
out=$dir/cvc4_limit/argv.log
require_exact_line "cvc4_limit htimeout command line" "htimeout " \
  "htimeout 4 cvc4 --tlimit 3000 --dump-unsat-cores-full $problem"
require_exact_line "cvc4_limit cvc4 command line" "cvc4 --t" \
  "cvc4 --tlimit 3000 --dump-unsat-cores-full $problem"

# A failed reconstruction and a retry.  Under GSMode 1 with CVC4 alone, each
# round makes one call, whose label names the entry of the greedy schedule
# it ran: the first call returns a core that cannot reconstruct g01, the
# second the capture for g01.  The retry case reconstructs the goal from the
# second record; with no retry allowed, hammer fails after the first, with
# the message that more retries could be allowed.
retry_message="Proof reconstruction failed for this ATP proof; trying another ATP proof..."
unusable_record=$(record_lines \
  "- inversions: spec_defs.vec" \
  "- status: Theorem" \
  "- inversion premises: spec_defs.vec")

case_section retry retry
forbid_line "retry prover error" "Error running "
get_unique_line "retry retry message" "$retry_message" > /dev/null
require_calls retry cvc4 2
mapfile -t successes < <(lines_with_prefix "CVC4 (")
[ "${#successes[@]}" -eq 2 ] ||
  fail "retry (prover successes: ${#successes[@]}; expected: 2)"
require_record "retry first proof" "${successes[0]}" "$unusable_record"
require_record "retry second proof" "${successes[1]}" "$g01_record"
get_unique_line "retry winning tactic" "Tactic " > /dev/null
tactic=$(proposed_tactic "retry tactic")
require_text "retry tactic" "$tactic" "inv: packet"
forbid_text "retry tactic" "$tactic" "vec"

case_section no_retry no_retry
forbid_line "no_retry prover error" "Error running "
forbid_line "no_retry retry message" "$retry_message"
require_calls no_retry cvc4 1
success=$(get_unique_line "no_retry prover success" "CVC4 (")
require_record "no_retry proof" "$success" "$unusable_record"
forbid_line "no_retry winning tactic" "Tactic "
require_exact_line "no_retry failure" "Hammer failed: " \
  "Hammer failed: proof reconstruction failed."
require_exact_line "no_retry retries" "You may allow more ATP-proof retries" \
  "You may allow more ATP-proof retries with 'Set Hammer ReconstrRetries N' (default: 3)."

echo "fake-prover assertions passed"
