#!/usr/bin/env bash
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM

mkdir -p "$tmp/i/f/nested"
printf '%% problem\n' > "$tmp/i/f/nested/goal.p"
printf 'd_size=1 min_occ=1 median_occ=1 k=1\n' > "$tmp/i/f/nested/goal.meta"

output=$(cd "$tmp" && make -n -f "$SCRIPT_DIR/../atp/Makefile" all)

if printf '%s\n' "$output" | grep -F '.meta' >/dev/null; then
  echo "ATP Makefile passed a metadata sidecar to a prover" >&2
  exit 1
fi

for prover in eprover vampire z3_tptp cvc4; do
  if ! printf '%s\n' "$output" | grep -F "$prover" | grep -F 'i/f/nested/goal.p' >/dev/null; then
    echo "ATP Makefile did not pass the TPTP problem to $prover" >&2
    exit 1
  fi
done

# The E rule keeps the proof records and the status line, whichever comment
# character E puts before it: E 3.5.11 writes "% SZS", older releases "# SZS".
# The stub prints, for a problem NAME.p, a status line with the comment
# character the name gives, between lines the filter must drop.
mkdir -p "$tmp/e/bin" "$tmp/e/i/f"
cat > "$tmp/e/bin/eprover" <<'STUB'
#!/usr/bin/env bash
problem=${*: -1}
case "$(basename "$problem" .p)" in
  percent) comment=% ;;
  hash) comment='#' ;;
  *) echo "unexpected problem $problem" >&2; exit 2 ;;
esac
echo "$comment Preprocessing class: FSMSSMSSSSSNFFN."
echo "fof(c_0_0, axiom, p, file('$problem', '\$_typeof_x'))."
echo "$comment SZS status ContradictoryAxioms"
echo "$comment Processed clauses                    : 3"
STUB
chmod +x "$tmp/e/bin/eprover"
: > "$tmp/e/i/f/percent.p"
: > "$tmp/e/i/f/hash.p"
if ! (cd "$tmp/e" && PATH="$tmp/e/bin:$PATH" make -s -f "$SCRIPT_DIR/../atp/Makefile" eprover) \
    > "$tmp/e/make.log" 2>&1; then
  echo "ATP Makefile E rule failed with the stub prover:" >&2
  cat "$tmp/e/make.log" >&2
  exit 1
fi
for comment in percent:% hash:'#'; do
  name=${comment%%:*}
  expected="fof(c_0_0, axiom, p, file('i/f/$name.p', '\$_typeof_x')).
${comment#*:} SZS status ContradictoryAxioms"
  if [ "$(cat "$tmp/e/o/eprover/$name.p")" != "$expected" ]; then
    echo "ATP Makefile E rule did not keep exactly the record and the '${comment#*:} SZS' status line; saved output:" >&2
    cat "$tmp/e/o/eprover/$name.p" >&2
    exit 1
  fi
done

echo "ATP Makefile input test passed"
