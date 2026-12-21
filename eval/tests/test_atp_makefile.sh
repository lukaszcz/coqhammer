#!/usr/bin/env bash
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM

mkdir -p "$tmp/i/f/nested"
printf '%% problem\n' > "$tmp/i/f/nested/goal.p"
printf '(check-sat)\n' > "$tmp/i/f/nested/goal.smt2"
printf 'd_size=1 min_occ=1 median_occ=1 k=1\n' > "$tmp/i/f/nested/goal.meta"

output=$(cd "$tmp" && make -n -f "$SCRIPT_DIR/../atp/Makefile" all)

if printf '%s\n' "$output" | grep -F '.meta' >/dev/null; then
  echo "ATP Makefile passed a metadata sidecar to a prover" >&2
  exit 1
fi

for prover in eprover vampire z3_tptp; do
  if ! printf '%s\n' "$output" | grep -F "$prover " | grep -F 'i/f/nested/goal.p"' >/dev/null; then
    echo "ATP Makefile did not pass goal.p to $prover" >&2
    exit 1
  fi
done

# Both cvc5 strategies read the SMT-LIB twin; only cvc5max adds its options.
# Each run is found by its own output path, so one cannot stand in for the other.
plain=$(printf '%s\n' "$output" | grep -F '> "o/cvc5/nested/goal.p"' || true)
max=$(printf '%s\n' "$output" | grep -F '> "o/cvc5max/nested/goal.p"' || true)
if ! printf '%s\n' "$plain" | grep -F 'cvc5 ' | grep -F 'i/f/nested/goal.smt2"' >/dev/null ||
   printf '%s\n' "$plain" | grep -F -- '--trigger-sel' >/dev/null ||
   ! printf '%s\n' "$max" | grep -F -- '--enum-inst --trigger-sel=max "i/f/nested/goal.smt2"' >/dev/null; then
  echo "ATP Makefile did not run cvc5 on goal.smt2, and cvc5max with its options" >&2
  exit 1
fi

echo "ATP Makefile input test passed"
