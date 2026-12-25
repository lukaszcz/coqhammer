#!/bin/bash
# run-fake-provers.sh <test>: compiles <test>.v with fake-prover first on PATH
# as vampire, eprover and cvc5, serving the "fake-output" files in order, and
# checks what hammer printed and how it ran the provers.
set -euo pipefail
test=$1
here=$(cd "$(dirname "$0")" && pwd -P)
read -r -a coqc <<< "${COQC:-rocq c}"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/coqhammer-fake.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/bin" "$tmp/state" "$tmp/a dir"
for p in vampire eprover cvc5; do ln -s "$here/fake-prover" "$tmp/bin/$p"; done
outputs=$(sed -n "s|^(\* fake-output: \(.*\) \*)\$|$here/\1|p" "$here/$test.v")
out=$tmp/out
PATH=$tmp/bin:$PATH TMPDIR="$tmp/a dir" FAKE_OUTPUTS=$outputs FAKE_ARGV_LOG=$tmp/argv \
  FAKE_STATE_DIR=$tmp/state "${coqc[@]}" -test-mode "$here/$test.v" > "$out" 2>&1 ||
  { cat "$out"; echo "$test: rocq c failed" >&2; exit 1; }

status=0
fail() { echo "$test assertion FAILED: $*" >&2; status=1; }
# The tactic hammer prints after the line "begin <lemma>".
tactic() {
  awk -v b="begin $1" '$0 == b { on = 1 } on && /^Replace the hammer tactic with:/ { getline; print; exit }' "$out"
}
# The output from the line "begin <lemma>" on, or up to the line $2.
section() {
  awk -v b="begin $1" -v e="${2:-}" '$0 == b { on = 1 } e != "" && $0 == e { on = 0 } on' "$out"
}

calls=$(wc -l < "$tmp/argv")
[ "$calls" -eq "$(wc -w <<< "$outputs")" ] || fail "$calls prover calls"
! grep -F "CoqHammer bug" "$out" >&2 || fail "a bug is reported"
case $test in
fake_provers)
  values=$(grep "^Current value of Hammer" "$out")
  [ "$(head -n 5 <<< "$values")" = "$(tail -n 5 <<< "$values")" ] || fail "Unset changes a default: $values"
  [ -n "$(tactic minimize_accepted)" ] && [[ $(tactic minimize_accepted) != *use:* ]] ||
    fail "minimize_accepted: $(tactic minimize_accepted)"
  [[ $(tactic minimize_fallback) == *use:*Nat.add_comm* ]] ||
    fail "minimize_fallback: $(tactic minimize_fallback)"
  [ "$(grep -c "Failed to parse a premise name in Vampire output" "$out")" -eq 2 ] || fail "unreadable_answer"
  ;;
fake_cvc5)
  grep -Eq '^cvc5 (.* )?--tlimit-per=3000( |$)' "$tmp/argv" || fail "the --tlimit-per of CVC5 at ATPLimit 3"
  [[ $(tactic dep_goal) == *"dep: on"* ]] || fail "dep_goal: $(tactic dep_goal)"
  ! section dep_goal "end dep_goal" |
    grep -qF "Trying reconstruction batch 4" || fail "dep_goal: the dep: on batch is late"
  grep -qxF "Ignoring the hypotheses that cannot be translated: e" "$out" || fail "the hypotheses left out"
  [[ $(tactic evar_context_cleared) == *"clear u." ]] || fail "evar_context_cleared: $(tactic evar_context_cleared)"
  ;;
fake_retries)
  grep -Eq '^cvc5 .*--trigger-sel=max .*\.smt2$' "$tmp/argv" || fail "the CVC5 max-trigger strategy on SMT-LIB"
  ! section first_batch_on_each | sed '/^Tactic .* succeeded/q' |
    grep -qF "Trying reconstruction batch 2" || fail "first_batch_on_each: a later batch came first"
  retry_message="Proof reconstruction failed for this ATP proof; trying another ATP proof..."
  [ "$(grep -cF "$retry_message" "$out")" -eq 4 ] || fail "four retries"
  section no_retry "begin retry" |
    grep -qF "Hammer failed: proof reconstruction failed." || fail "no_retry message"
  section unproved |
    grep -qF "Hammer failed: proof reconstruction failed." || fail "retry_unproved message"
  [ -s "$tmp/state/hang" ] || fail "interrupted: the prover did not start"
  ! kill "$(cat "$tmp/state/hang")" 2>/dev/null || fail "interrupted: a prover is left running"
  ;;
*) fail "no assertions" ;;
esac
[ "$status" -eq 0 ] || cat "$out"
exit $status
