#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Checks the runs of hook_modes.v that run-hook-modes.sh kept in the given
# directory, one subdirectory per run.  The problems are checked only in what
# does not depend on which premises are selected: the axioms of the goal's
# hypotheses, the conjecture and their lines in the sidecar; and in those
# only in their names and shape, not in how global symbols are spelled.
set -euo pipefail

dir=$1
here=$(dirname "$0")
assert_context="hook_modes"
# shellcheck source=transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

make_scratch_dir

# rocq c exited with <status> in the run <run>.
require_status() {
  local run=$1
  local expected=$2
  local status
  status=$(cat "$dir/$run/status")
  [ "$status" = "$expected" ] ||
    fail "$run (rocq c exited with $status; expected $expected)"
}

# The files and directories under <run>/<subdir> are exactly <entry>...,
# given relative to <subdir> in any order; with no <entry>, <subdir> does not
# exist.
require_entries() {
  local run=$1
  local subdir=$2
  shift 2
  local actual expected
  if (($# == 0)); then
    [ ! -e "$dir/$run/$subdir" ] || fail "$run ($subdir exists; expected none)"
    return
  fi
  actual=$(cd "$dir/$run" && { [ ! -e "$subdir" ] || find "$subdir" -mindepth 1; } |
             sed "s|^$subdir/||" | LC_ALL=C sort | tr '\n' ' ')
  expected=$(printf '%s\n' "$@" | LC_ALL=C sort | tr '\n' ' ')
  [ "$actual" = "$expected" ] ||
    fail "$run (entries under $subdir: $actual; expected: $expected)"
}

# Point the library's $out at a file of the run <run>.
in_file() {
  out=$dir/$1/$2
  [ -f "$out" ] || fail "$1 (no file $2)"
}

# The file <file> of the run <run> is one line, which begins with <prefix>.
require_one_line() {
  local run=$1
  local file=$2
  local prefix=$3
  local lines
  in_file "$run" "$file"
  mapfile -t lines < "$out"
  if [ "${#lines[@]}" != 1 ] || [[ ${lines[0]} != "$prefix"* ]]; then
    fail "$run ($file: $(tr '\n' ' ' < "$out"); expected one line beginning with: $prefix)"
  fi
}

# The error rocq c reported for the hook in the run <run> is <message>.
require_hook_error() {
  local run=$1
  local message=$2
  local actual
  actual=$(grep -o 'Hammer error: .*' "$dir/$run/rocq.log" || true)
  [ "$actual" = "Hammer error: $message" ] ||
    fail "$run (error: ${actual:-none}; expected: Hammer error: $message)"
}

# The entries under atp/problems of a gen-atp run at the cells <cell>...
problem_entries() {
  local cell
  for cell in "$@"; do
    printf '%s\n' "$cell" "$cell/g05.meta" "$cell/g05.p" "$cell/g05.prov" \
                  "$cell/p01.meta" "$cell/p01.p" "$cell/p01.prov"
  done
}

# The directories reconstr makes under out at the cells <cell>..., one for
# each prover at each cell, whether or not it writes a result there.
out_dirs() {
  local cell prover
  for cell in "$@"; do
    for prover in cvc4 eprover vampire z3; do
      printf '%s\n' "$prover-$cell"
    done
  done
}

all_cells=(knn-32 knn-64 knn-128 knn-256 knn-1024
           nbayes-32 nbayes-64 nbayes-128 nbayes-256 nbayes-1024)

# The introduced conjecture of p01: an atom over the constant cn of n, with
# no quantifier.
atom_over_n='^fof\('"'"'_HAMMER_GOAL'"'"', conjecture, c[[:alnum:]_]*\(cn\)\)\.$'

# With no coqhammer.opt each call warns and does nothing.
require_status none 0
[ "$(grep -cxF 'Warning: coqhammer.opt: No such file or directory' "$dir/none/rocq.log")" = 2 ] ||
  fail "none (expected two warnings about the missing coqhammer.opt)"
require_entries none atp
require_entries none out

# gen-atp at the one cell knn-32: the problem of p01 is the unintroduced
# goal, with no hypothesis, whose conjecture holds the quantifier.
require_status gen 0
mapfile -t entries < <(problem_entries knn-32)
require_entries gen atp/problems "${entries[@]}"
in_file gen atp/problems/knn-32/p01.p
forbid_line "gen: no typing axiom of n" "fof('\$_typeof_n',"
forbid_line "gen: no axiom of a hypothesis H" "fof('H',"
require_line "gen: the conjecture holds the quantifier" "fof('_HAMMER_GOAL', conjecture, !["
in_file gen atp/problems/knn-32/p01.prov
if grep -q 'hyp:' "$out"; then
  fail "gen (a formula of the unintroduced problem comes from a hypothesis)"
fi

# gen-atp intros at knn-64 and knn-32, in this order: the problem of p01 has
# the axioms of the introduced n and H, from their hypotheses, and the
# conjecture is the atom over the constants.  The proof after the hook goes
# through on the goal as stated.
require_status gen_intros 0
mapfile -t entries < <(problem_entries knn-32 knn-64)
require_entries gen_intros atp/problems "${entries[@]}"
select_section "$dir/gen_intros/rocq.log" "Processing theorem " "p01..."
[ "$(lines_with_prefix "Parameters: " | tr '\n' ' ')" = "Parameters: knn-64 Parameters: knn-32 " ] ||
  fail "gen_intros (p01 not generated at knn-64, then at knn-32)"
for cell in knn-32 knn-64; do
  in_file gen_intros "atp/problems/$cell/p01.p"
  read_unique_line "gen_intros $cell: the typing axiom of n" "fof('\$_typeof_n', axiom, "
  require_text "gen_intros $cell: the typing axiom of n" "$unique_line" "(cn)"
  read_unique_line "gen_intros $cell: the axiom of H" "fof('H', axiom, "
  read_unique_line "gen_intros $cell: the conjecture" "fof('_HAMMER_GOAL', conjecture, "
  [[ $unique_line =~ $atom_over_n ]] ||
    fail "gen_intros $cell: the conjecture ($unique_line; expected an atom over cn)"
  in_file gen_intros "atp/problems/$cell/p01.prov"
  require_exact_line "gen_intros $cell: the origin of the typing of n" "\$_typeof_n"$'\t' \
    "\$_typeof_n"$'\t'"hyp:n"
  require_exact_line "gen_intros $cell: the origin of H" "H"$'\t' "H"$'\t'"hyp:H"
done

# reconstr with every cell: of the three outputs for g05, the Theorem and
# the ContradictoryAxioms ones are replayed and reconstruct the goal, and the
# Timeout one is not replayed.
require_status reconstr 0
mapfile -t entries < <(out_dirs "${all_cells[@]}")
require_entries reconstr out "${entries[@]}" eprover-knn-32/g05.out vampire-knn-32/g05.out
require_one_line reconstr out/vampire-knn-32/g05.out "Success g05 vampire-knn-32 "
require_one_line reconstr out/eprover-knn-32/g05.out "Success g05 eprover-knn-32 "

# reconstr intros at knn-32 and knn-64: the replays run on the introduced
# goal.  The core naming H reconstructs it; the one that does not clears H
# and fails.  The output at knn-128, not a cell of the run, is not replayed.
require_status reconstr_intros 0
mapfile -t entries < <(out_dirs knn-32 knn-64)
require_entries reconstr_intros out "${entries[@]}" cvc4-knn-32/p01.out cvc4-knn-64/p01.out
require_one_line reconstr_intros out/cvc4-knn-32/p01.out "Success p01 cvc4-knn-32 "
require_one_line reconstr_intros out/cvc4-knn-64/p01.out "Failure p01 cvc4-knn-64"

# check writes nothing, and prove proves p01 with Tactics.fcrush; the proof
# after the hook goes through, in the introduced mode on the restored goal.
for run in check check_intros; do
  require_status "$run" 0
  require_entries "$run" atp
  require_entries "$run" out
done
for run in prove prove_intros; do
  require_status "$run" 0
  require_entries "$run" out g05.out p01.out
  require_one_line "$run" out/p01.out "Success p01"
done

# A configuration the hook rejects fails the first call, which writes
# nothing.
require_status bad_cell 1
require_hook_error bad_cell "Invalid cell knn-33 in COQHAMMER_HOOK_CELLS; expected one of: knn-32, knn-64, knn-128, knn-256, knn-1024, nbayes-32, nbayes-64, nbayes-128, nbayes-256, nbayes-1024."
require_entries bad_cell atp
require_status bad_line 1
require_hook_error bad_line "Malformed first line of coqhammer.opt: \"gen-atp intros now\"; expected \"<mode>\" or \"<mode> intros\"."
require_entries bad_line atp
require_status empty_opt 1
require_hook_error empty_opt "Malformed first line of coqhammer.opt: \"\"; expected \"<mode>\" or \"<mode> intros\"."
require_entries empty_opt atp

echo "hook_modes assertions passed"
