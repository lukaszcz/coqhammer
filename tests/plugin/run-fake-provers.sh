#!/bin/bash
# Compiles fake_provers.v with fake-prover first on PATH as vampire, eprover
# and cvc5, serving the "fake-output" files in order, and checks what hammer
# printed and how it ran the provers.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
read -r -a coqc <<< "${COQC:-rocq c}"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/coqhammer-fake.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/bin" "$tmp/state"
for p in vampire eprover cvc5; do ln -s "$here/fake-prover" "$tmp/bin/$p"; done
outputs=$(sed -n "s|^(\* fake-output: \(.*\) \*)\$|$here/\1|p" "$here/fake_provers.v")
out=$tmp/out
PATH=$tmp/bin:$PATH FAKE_OUTPUTS=$outputs FAKE_ARGV_LOG=$tmp/argv \
  FAKE_STATE_DIR=$tmp/state "${coqc[@]}" -test-mode "$here/fake_provers.v" > "$out" 2>&1 ||
  { cat "$out"; echo "fake_provers: rocq c failed" >&2; exit 1; }

status=0
fail() { echo "fake_provers assertion FAILED: $*" >&2; status=1; }
# The tactic hammer prints after the line "begin <lemma>".
tactic() {
  awk -v b="begin $1" '$0 == b { on = 1 } on && /^Replace the hammer tactic with:/ { getline; print; exit }' "$out"
}

calls=$(wc -l < "$tmp/argv")
[ "$calls" -eq "$(wc -w <<< "$outputs")" ] || fail "$calls prover calls"
grep -Eq '^cvc5 (.* )?--tlimit-per=3000( |$)' "$tmp/argv" || fail "the --tlimit-per of CVC5 at ATPLimit 3"
grep -Eq '^cvc5 .*--trigger-sel=max .*\.smt2$' "$tmp/argv" || fail "the CVC5 max-trigger strategy on SMT-LIB"
[ -n "$(tactic minimize_accepted)" ] && [[ $(tactic minimize_accepted) != *use:* ]] ||
  fail "minimize_accepted: $(tactic minimize_accepted)"
[[ $(tactic minimize_fallback) == *use:*Nat.add_comm* ]] ||
  fail "minimize_fallback: $(tactic minimize_fallback)"
[[ $(tactic dep_goal) == *"dep: on"* ]] || fail "dep_goal: $(tactic dep_goal)"
! awk '/^begin dep_goal/ { on = 1 } /^end dep_goal/ { on = 0 } on' "$out" |
  grep -qF "Trying reconstruction batch 4" || fail "dep_goal: the dep: on batch is late"
! awk '/^begin first_batch_on_each/ { on = 1 } on' "$out" | sed '/^Tactic .* succeeded/q' |
  grep -qF "Trying reconstruction batch 2" || fail "first_batch_on_each: a later batch came first"
retry_message="Proof reconstruction failed for this ATP proof; trying another ATP proof..."
[ "$(grep -cF "$retry_message" "$out")" -eq 4 ] || fail "four retries"
awk '/^begin no_retry/ { on = 1 } /^begin retry/ { on = 0 } on' "$out" |
  grep -qF "Hammer failed: proof reconstruction failed." || fail "no_retry message"
awk '/^begin unproved/ { on = 1 } on' "$out" |
  grep -qF "Hammer failed: proof reconstruction failed." || fail "retry_unproved message"
! kill "$(cat "$tmp/state/hang")" 2>/dev/null || fail "interrupted: a prover is left running"
values=$(grep "^Current value of Hammer" "$out")
[ "$(head -n 5 <<< "$values")" = "$(tail -n 5 <<< "$values")" ] || fail "Unset changes a default: $values"
[[ $(tactic evar_hyp_unlinked) == *"clear e." ]] || fail "evar_hyp_unlinked: $(tactic evar_hyp_unlinked)"
grep -qxF "Retrying with the hypotheses that mention existential variables: e" "$out" || fail "evar_hyp_retry"
grep -qxF "Retrying without the other goals that share existential variables" "$out" || fail "a retry without the siblings"
grep -qxF "The values of existential variables were chosen without the other goals that share them" "$out" ||
  fail "a value chosen without the siblings"
[[ $(awk '/^begin evar_sauto/ { on = 1; next } on' "$out" | sed 1q) == "Replace the hammer tactic with: "* ]] || fail "evar_sauto"
grep -A 1 -F "instantiate (2 := nat)." "$out" | grep -qF "instantiate (1 := 0)." || fail "the script for a type and its value"
[ "$(grep -cF "run hammer before the variable is introduced" "$out")" -eq 1 ] || fail "the advice for existential variables"
[[ $(tactic evar_context_cleared) == *"clear u." ]] || fail "evar_context_cleared: $(tactic evar_context_cleared)"
grep -qxF "Ignoring the hypotheses that cannot be translated: e" "$out" || fail "the hypotheses left out"
[ "$(grep -c "^Ignoring the hypotheses .*: h, u$\|^Ignoring the other goals .*: A .* ?m = n$" "$out")" -eq 2 ] || fail "what evar_unreadable leaves out"
! grep -F "CoqHammer bug" "$out" >&2 || fail "a bug is reported"
[ "$status" -eq 0 ] || cat "$out"
exit $status
