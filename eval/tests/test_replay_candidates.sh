#!/usr/bin/env bash
# The confirmation grid replays in Rocq the ATP outputs whose status is
# Theorem or ContradictoryAxioms, as the plugin's hook does.  Check that the
# harness reads a status line with the plugin's grammar, that the validator and
# summarize-confirmation.py agree on the candidates, that an Unsatisfiable
# output counts as an ATP success only, and that a Timeout or a GaveUp output
# counts as neither.  Then, when the plugin is installed, replay a canned
# ContradictoryAxioms core with the hook and summarize the result.
# The validator reads the premises and provers arrays dynamically.
# shellcheck disable=SC2034
set -euo pipefail

eval_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
# shellcheck source=eval/grid-checkpoint-lib.sh
# shellcheck disable=SC1091
source "$eval_dir/grid-checkpoint-lib.sh"
# shellcheck source=eval/tests/shell-test-lib.sh
# shellcheck disable=SC1091
source "$eval_dir/tests/shell-test-lib.sh"
eval "$(extract_shell_function "$eval_dir/run-confirmation-grid.sh" validate_reconstruction_run)"

summarizer="$eval_dir/tools/summarize-confirmation.py"
screening_summarizer="$eval_dir/tools/summarize-screening.py"
premise_summarizer="$eval_dir/tools/summarize-premise-screening.py"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/replay-candidates.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() {
  echo "test_replay_candidates: $*" >&2
  exit 1
}

# A status line has the grammar of the plugin's reader
# (Atp_names.szs_success_of_line): an optional "#" or "%" in the first column,
# then the blank-separated words "SZS status STATUS".  Each line below with the
# status it reports, "-" for none; the plugin replays it when that status is
# Theorem or ContradictoryAxioms.
status_lines=(
  Theorem '% SZS status Theorem'
  ContradictoryAxioms '# SZS status ContradictoryAxioms for problem'
  Theorem 'SZS status Theorem'
  Theorem '%SZS status Theorem'
  Theorem $'% SZS\tstatus Theorem'
  Theorem $'%\tSZS status\tTheorem\tfor problem'
  Theorem $'% SZS status Theorem\r'
  Unsatisfiable '% SZS status Unsatisfiable'
  GaveUp '% SZS status GaveUp for problem'
  Theorems '% SZS status Theorems'
  - ' % SZS status Theorem'
  - '%% SZS status Theorem'
  - 'foo SZS status Theorem'
  - '% SZS status Theorem:'
  - '% SZS statusTheorem'
  - '% szs status Theorem'
)
terminal_statuses='Theorem|CounterTheorem|Unsatisfiable|Satisfiable|CounterSatisfiable|ContradictoryAxioms|GaveUp|Timeout|ResourceOut|MemoryOut|Unknown|Incomplete'

is_one_of() {
  [[ "$1" =~ ^($2)$ ]]
}

holds() {
  if "$@"; then echo yes; else echo no; fi
}

# Check that COMMAND holds of the output of the current line exactly when its
# expected status is one of STATUSES.
expect_predicate() {
  local what="$1" statuses="$2" actual wanted
  shift 2
  actual=$(holds "$@")
  wanted=$(holds is_one_of "$expected" "$statuses")
  [ "$actual" = "$wanted" ] ||
    fail "an output with the line $shown is $what: $actual, expected $wanted"
}

# Each line as the whole status part of an output after a proof record: the
# status szs_status reads, replay candidacy, a consistency hit (an ATP success)
# and completeness (a terminal status).  The table also goes to the Python
# side below.
lines="$tmp/status-lines"
mkdir -p "$lines"
: > "$lines/expected.tsv"
for ((i = 0; i < ${#status_lines[@]}; i += 2)); do
  expected=${status_lines[i]}
  line=${status_lines[i + 1]}
  output="$lines/$((i / 2)).p"
  printf "fof(a, axiom, p, file('a.p', a)).\n%s\n" "$line" > "$output"
  printf '%s\t%s\n' "$output" "$expected" >> "$lines/expected.tsv"
  shown=$(printf %q "$line")
  status=$(szs_status "$output") || status=-
  [ "$status" = "$expected" ] ||
    fail "szs_status read $status, not $expected, from the line $shown"
  expect_predicate "a replay candidate" "$SZS_REPLAY_STATUSES" \
    atp_output_is_replay_candidate "$output"
  expect_predicate "a consistency hit" "$SZS_SUCCESS_STATUSES" \
    grep -Eq "$CONSISTENCY_HIT_RE" "$output"
  expect_predicate "complete" "$terminal_statuses" szs_terminal_status "$output"
done

# An output with several status lines has the status of the first, and is not
# complete.
printf '%% SZS status GaveUp\n%% SZS status Theorem\n' > "$lines/several.p"
[ "$(szs_status "$lines/several.p")" = GaveUp ] ||
  fail "szs_status did not read the first of several status lines"
if szs_terminal_status "$lines/several.p"; then
  fail "szs_terminal_status accepted an output with two status lines"
fi

# The summarizers read the same lines alike.
python3 - "$lines/expected.tsv" "$SZS_REPLAY_STATUSES" "$SZS_SUCCESS_STATUSES" \
    "$terminal_statuses" "$summarizer" "$screening_summarizer" "$premise_summarizer" <<'PY' ||
import runpy
import sys
from pathlib import Path

table, replay, success, terminal, *paths = sys.argv[1:]
replay, success, terminal = (set(statuses.split("|")) for statuses in (replay, success, terminal))
# The summarizers import their sibling szs_status, which only a direct run
# finds on sys.path by itself.
sys.path.insert(0, str(Path(paths[0]).parent))
import szs_status

tools = {Path(path).name: runpy.run_path(path) for path in paths}
confirmation = tools["summarize-confirmation.py"]
screening = tools["summarize-screening.py"]
premise = tools["summarize-premise-screening.py"]
errors = []
for row in Path(table).read_text().splitlines():
    output, expected = row.split("\t")
    path = Path(output)
    text = path.read_text()
    line = repr(text.splitlines()[1])

    def check(what, actual, wanted):
        if actual != wanted:
            errors.append(f"{what} for the line {line}: {actual!r}, expected {wanted!r}")

    match = szs_status.SZS_STATUS_RE.search(text)
    check("szs_status.py SZS_STATUS_RE", match.group(1) if match else "-", expected)
    check("szs_status.py CONSISTENCY_HIT_RE",
          szs_status.CONSISTENCY_HIT_RE.search(text) is not None, expected in success)
    check("summarize-confirmation.py candidacy",
          confirmation["szs_status"](path) in confirmation["RECONSTRUCTABLE_STATUSES"],
          expected in replay)
    check("summarize-screening.py counts", screening["atp_status_counts"]([path]),
          {f"atp_{status}": int(status == expected) for status in screening["ATP_SUCCESS_STATUSES"]})
    try:
        status = premise["terminal_status"](path, prover="vampire")
    except ValueError:
        status = "-"
    check("summarize-premise-screening.py terminal_status", status,
          expected if expected in terminal else "-")
if errors:
    raise SystemExit("\n".join(errors))
PY
  fail "the summarizers read a status line otherwise than the harness"

# The grid's dimensions, as the summarizer requires them.
grid_dimension() {
  python3 -c 'import os, runpy, sys
sys.path.insert(0, os.path.dirname(sys.argv[1]))
print(*runpy.run_path(sys.argv[1])[sys.argv[2]])' \
    "$summarizer" "$1"
}
read -ra corpora <<< "$(grid_dimension CORPORA)"
read -ra premises <<< "$(grid_dimension PREMISES)"
read -ra provers <<< "$(grid_dimension PROVERS)"
read -ra consistency_provers <<< "$(grid_dimension CONSISTENCY_PROVERS)"
corpus=${corpora[0]}
premise=${premises[0]}
prover=${provers[0]}

# A complete grid of checkpoint lists under ROOT/current, all of them empty but
# for the cell of $corpus, $premise and $prover, which make_cell fills.
make_grid() {
  local root="$1" c p v
  for c in "${corpora[@]}"; do
    mkdir -p "$root/current/$c"
    for p in "${premises[@]}"; do
      : > "$root/current/$c/generated-$p.lst"
      for v in "${provers[@]}"; do
        : > "$root/current/$c/prover-outputs-$v-$p.lst"
      done
      for v in "${consistency_provers[@]}"; do
        : > "$root/current/$c/consistency-outputs-$v-$p.lst"
      done
    done
  done
}

cell_dir() {
  printf '%s\n' "$1/current/$corpus"
}

# Add the problem NAME to the cell with the prover output read from stdin.
add_attempt() {
  local root="$1" name="$2" dir
  dir=$(cell_dir "$root")
  mkdir -p "$dir/atp-problems/$premise" "$dir/prover-outputs/$prover-$premise"
  echo "fof(c, conjecture, \$true)." > "$dir/atp-problems/$premise/$name.p"
  cat > "$dir/prover-outputs/$prover-$premise/$name.p"
  echo "$dir/atp-problems/$premise/$name.p" >> "$dir/generated-$premise.lst"
  echo "$dir/prover-outputs/$prover-$premise/$name.p" >> "$dir/prover-outputs-$prover-$premise.lst"
}

# Record the cell's reconstruction run, with the outputs present in
# reconstr-outputs, as run_reconstruction does.
finish_reconstruction() {
  local root="$1" log="${2:-/dev/null}" dir
  dir=$(cell_dir "$root")
  mkdir -p "$dir/reconstr-outputs"
  echo "problems/$corpus.v" > "$dir/reconstr-prepared-files.lst"
  echo "reconstruction_exit=0" > "$dir/reconstruction.status"
  cp "$log" "$dir/reconstr.full.log"
  find "$dir/reconstr-outputs" -type f | sort > "$dir/reconstr-outputs.lst"
}

reconstruction_output() {
  printf '%s\n' "$(cell_dir "$1")/reconstr-outputs/$prover-$premise/$2.out"
}

write_reconstruction() {
  local output
  output=$(reconstruction_output "$1" "$2")
  mkdir -p "$(dirname "$output")"
  echo "$3 $2 $prover-$premise hauto" > "$output"
}

summarize() {
  python3 "$summarizer" "$1" "$1/summary.tsv" "$1/analysis.md"
}

# Print the given columns of the summary row of the cell, one per line, as
# column=value.
cell_counts() {
  local root="$1"
  shift
  python3 - "$root/summary.tsv" "$corpus" "$premise" "$prover" "$@" <<'PY'
import csv, sys
path, corpus, premise, prover, *columns = sys.argv[1:]
with open(path, newline="") as f:
    rows = [row for row in csv.DictReader(f, delimiter="\t")
            if (row["corpus"], row["premise"], row["prover"]) == (corpus, premise, prover)]
assert len(rows) == 1, rows
for column in columns:
    print(f"{column}={rows[0][column]}")
PY
}

expect_counts() {
  local root="$1" expected="$2" actual
  shift 2
  actual=$(cell_counts "$root" "$@")
  [ "$actual" = "$expected" ] ||
    fail "summary counts differ from the expected ones:"$'\n'"$(diff <(echo "$expected") <(echo "$actual"))"
}

count_columns=(
  theorems atp_Theorem atp_ContradictoryAxioms atp_Unsatisfiable
  reconstructable reconstructable_Theorem reconstructable_ContradictoryAxioms
  recon_successes recon_successes_Theorem recon_successes_ContradictoryAxioms
)

# One output of each status; the GaveUp one carries the same proof records as
# the ContradictoryAxioms one, which do not make it a candidate.
grid="$tmp/grid"
make_grid "$grid"
records="fof(a, axiom, p, file('atp/problems/$premise/ca.p', a)).
fof(b, axiom, ~p, file('atp/problems/$premise/ca.p', b))."
printf '# SZS status Theorem\n%s\n' "$records" | add_attempt "$grid" thm
printf '%% SZS status ContradictoryAxioms\n%s\n' "$records" | add_attempt "$grid" ca
printf '%% SZS status Unsatisfiable\n%s\n' "$records" | add_attempt "$grid" unsat
printf '%% SZS status Timeout\n' | add_attempt "$grid" timeout
printf '%% SZS status GaveUp\n%s\n' "$records" | add_attempt "$grid" gaveup
write_reconstruction "$grid" thm Failure
write_reconstruction "$grid" ca Success
finish_reconstruction "$grid"
cell=$(cell_dir "$grid")

validate_reconstruction_run "$cell" ||
  fail "validator rejected one reconstruction output for each Theorem and ContradictoryAxioms output"
summarize "$grid" || fail "summarize-confirmation.py failed on the grid"
expect_counts "$grid" "theorems=3
atp_Theorem=1
atp_ContradictoryAxioms=1
atp_Unsatisfiable=1
reconstructable=2
reconstructable_Theorem=1
reconstructable_ContradictoryAxioms=1
recon_successes=1
recon_successes_Theorem=0
recon_successes_ContradictoryAxioms=1" "${count_columns[@]}"

# The ContradictoryAxioms output is a candidate: without its reconstruction
# both the validator and the summarizer reject the run.
mv "$(reconstruction_output "$grid" ca)" "$tmp/ca.out"
finish_reconstruction "$grid"
if validate_reconstruction_run "$cell"; then
  fail "validator accepted a run without the ContradictoryAxioms reconstruction"
fi
if summarize "$grid" 2> "$tmp/summarize.err"; then
  fail "summarize-confirmation.py accepted a run without the ContradictoryAxioms reconstruction"
fi
grep -Fq "required reconstruction output is missing: $(reconstruction_output "$grid" ca)" \
    "$tmp/summarize.err" ||
  fail "summarize-confirmation.py failed for another reason: $(cat "$tmp/summarize.err")"
mv "$tmp/ca.out" "$(reconstruction_output "$grid" ca)"

# Nor is any other output a candidate: a reconstruction of one is unexpected.
for name in unsat timeout gaveup; do
  write_reconstruction "$grid" "$name" Failure
  finish_reconstruction "$grid"
  if validate_reconstruction_run "$cell"; then
    fail "validator accepted a reconstruction of the $name output"
  fi
  rm "$(reconstruction_output "$grid" "$name")"
done
finish_reconstruction "$grid"
validate_reconstruction_run "$cell" || fail "validator rejected the restored run"

# Replay a ContradictoryAxioms core with the plugin's hook, as the grid's
# reconstruction does: `make reconstr` in a copy of the eval Makefile.
probe="$tmp/probe"
mkdir -p "$probe"
echo 'From Hammer Require Import Hammer.' > "$probe/probe.v"
if ! (cd "$probe" && rocq c probe.v) > "$probe/log" 2>&1; then
  echo "test_replay_candidates: skipping the replay, the plugin is not installed:"
  cat "$probe/log"
  exit 0
fi

name=fin0_contradictory
replay="$tmp/replay"
mkdir -p "$replay/problems" "$replay/tools" "$replay/atp/o/$prover-$premise" "$replay/out"
cp "$eval_dir/Makefile" "$replay/Makefile"
cp "$eval_dir/tools/rocq-compile-supervisor.sh" "$replay/tools/"
cat > "$replay/problems/fin0.v" <<EOF
From Hammer Require Import Hammer.
From Stdlib Require Vectors.Fin.

Goal forall x : Fin.t 0, False.
Proof.
  intros x.
  hammer_hook "fin0" "$name".
Abort.
EOF
# What E prover answered on the problem the hook generated for this goal.
# Fin.t 0 is empty, so the axioms alone are contradictory.
cat > "$replay/atp/o/$prover-$premise/$name.p" <<'EOF'
% SZS status ContradictoryAxioms
% SZS output start CNFRefutation
fof('$_inversion_Stdlib.Vectors.Fin.t', axiom, ![X139, X140]:((cCorelib_2eInit_2eDatatypes_2enat___24t(X139)=>(cStdlib_2eVectors_2eFin_2et___24t(X139,X140)=>(?[X141]:((cCorelib_2eInit_2eDatatypes_2enat___24t(X141)&(X139=cCorelib_2eInit_2eDatatypes_2eS___24a1(X141)&X140=cStdlib_2eVectors_2eFin_2eF1___24a1(X141))))|?[X142]:((cCorelib_2eInit_2eDatatypes_2enat___24t(X142)&?[X143]:((cStdlib_2eVectors_2eFin_2et___24t(X142,X143)&(X139=cCorelib_2eInit_2eDatatypes_2eS___24a1(X142)&X140=cStdlib_2eVectors_2eFin_2eFS___24a2(X142,X143)))))))))), file('atp/problems/knn-32/fin0_contradictory.p', '$_inversion_Stdlib.Vectors.Fin.t')).
fof('$_discrim_Corelib.Init.Datatypes.O$Corelib.Init.Datatypes.S', axiom, ![X86]:(~(cCorelib_2eInit_2eDatatypes_2eO=cCorelib_2eInit_2eDatatypes_2eS___24a1(X86))), file('atp/problems/knn-32/fin0_contradictory.p', '$_discrim_Corelib.Init.Datatypes.O$Corelib.Init.Datatypes.S')).
fof('$adef_Corelib.Init.Datatypes.S_$a1', axiom, ![X182]:(happ(cCorelib_2eInit_2eDatatypes_2eS,X182)=cCorelib_2eInit_2eDatatypes_2eS___24a1(X182)), file('atp/problems/knn-32/fin0_contradictory.p', '$adef_Corelib.Init.Datatypes.S_$a1')).
fof('$_typeof_x', axiom, cStdlib_2eVectors_2eFin_2et___24t(cCorelib_2eInit_2eDatatypes_2eO,cx), file('atp/problems/knn-32/fin0_contradictory.p', '$_typeof_x')).
fof('$_typeof_Corelib.Init.Datatypes.O', axiom, cCorelib_2eInit_2eDatatypes_2enat___24t(cCorelib_2eInit_2eDatatypes_2eO), file('atp/problems/knn-32/fin0_contradictory.p', '$_typeof_Corelib.Init.Datatypes.O')).
% SZS output end CNFRefutation
EOF
echo reconstr > "$replay/coqhammer.opt"
replay_status=0
make -C "$replay" reconstr > "$replay/make.log" 2>&1 || replay_status=$?
out="$replay/out/$prover-$premise/$name.out"
if [ "$replay_status" -ne 0 ] || [ ! -f "$out" ] || [[ "$(head -c 8 "$out")" != "Success " ]]; then
  echo "test_replay_candidates: replaying the ContradictoryAxioms core did not succeed" >&2
  echo "--- make reconstr exited with $replay_status; $out:" >&2
  cat "$out" >&2 2>/dev/null || echo "(missing)" >&2
  echo "--- make.log:" >&2
  cat "$replay/make.log" >&2
  for log in "$replay"/logs/reconstr/*.log; do
    echo "--- $log:" >&2
    cat "$log" >&2
  done
  exit 1
fi

# Summarize the replay as run_reconstruction records it.
grid="$tmp/replay-grid"
make_grid "$grid"
add_attempt "$grid" "$name" < "$replay/atp/o/$prover-$premise/$name.p"
mkdir -p "$(cell_dir "$grid")/reconstr-outputs"
cp -R "$replay/out/." "$(cell_dir "$grid")/reconstr-outputs/"
cat "$replay/make.log" "$replay"/logs/reconstr/*.log > "$tmp/reconstr.full.log"
finish_reconstruction "$grid" "$tmp/reconstr.full.log"
validate_reconstruction_run "$(cell_dir "$grid")" ||
  fail "validator rejected the replayed ContradictoryAxioms run"
summarize "$grid" || fail "summarize-confirmation.py failed on the replayed run"
expect_counts "$grid" "theorems=1
atp_Theorem=0
atp_ContradictoryAxioms=1
atp_Unsatisfiable=0
reconstructable=1
reconstructable_Theorem=0
reconstructable_ContradictoryAxioms=1
recon_successes=1
recon_successes_Theorem=0
recon_successes_ContradictoryAxioms=1" "${count_columns[@]}"

echo "test_replay_candidates: OK"
