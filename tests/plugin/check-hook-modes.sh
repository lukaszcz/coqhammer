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

# The hook name of sh_name, which a shell would read otherwise.
sh_name='sh$HOME`id`"q\c'

# The goals hook_modes.v calls the hook on, and those of them that get a
# problem: the context of cen_evar cannot be read, and a primitive array,
# which cannot be translated, is in a hypothesis of cen_array and in a
# constructor of the family of the hypothesis of cen_unread_ctors.
goals=(p01 g05 cen_vec cen_bool cen_forall cen_forall_compound cen_proplist
       cen_eq cen_ev_var cen_two cen_ev_add cen_noninformative "$sh_name" opts_kept
       cen_evar cen_array cen_unread_ctors)
translated=("${goals[@]:0:14}")

# The entries under atp/problems of a gen-atp run at the cells <cell>...
problem_entries() {
  local cell goal
  for cell in "$@"; do
    printf '%s\n' "$cell"
    for goal in "${translated[@]}"; do
      printf '%s\n' "$cell/$goal.meta" "$cell/$goal.p" "$cell/$goal.prov"
    done
  done
}

census_header=$'goal\tfamilies\tctor_headed_families\thyp_pred\thyp_data\thyp_pred_at_ctor\thyp_data_at_ctor\thyp_single_ctor\tcompound_params\texpanded_in_term_position\tpoly_pred_tyvar\tprop_as_type_param\terrors'

# The file census/<goal>.tsv of the run <run> is the census header and one
# row for <goal>, whose fields are as given by each <field>=<value>.
require_census() {
  local run=$1
  local goal=$2
  shift 2
  local lines fields names i pair
  in_file "$run" "census/$goal.tsv"
  mapfile -t lines < "$out"
  [ "${#lines[@]}" = 2 ] && [ "${lines[0]}" = "$census_header" ] ||
    fail "$run (census/$goal.tsv is not the header and one row)"
  # A TAB is a blank to read, which would merge the empty fields.
  mapfile -t -d $'\t' names < <(printf '%s\t' "${lines[0]}")
  mapfile -t -d $'\t' fields < <(printf '%s\t' "${lines[1]}")
  [ "${fields[0]}" = "$goal" ] || fail "$run (census/$goal.tsv: row of ${fields[0]})"
  for pair in "$@"; do
    for i in "${!names[@]}"; do
      [ "${names[$i]}" != "${pair%%=*}" ] || break
    done
    [ "${names[$i]}" = "${pair%%=*}" ] || fail "$run (no census field ${pair%%=*})"
    [ "${fields[$i]-}" = "${pair#*=}" ] ||
      fail "$run (census of $goal: ${names[$i]}=${fields[$i]-}; expected ${pair#*=})"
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
[ "$(grep -cxF 'Warning: coqhammer.opt: No such file or directory' "$dir/none/rocq.log")" = "${#goals[@]}" ] ||
  fail "none (expected a warning about the missing coqhammer.opt for each goal)"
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

# gen-atp at knn-256, then knn-32: the problems of knn-32 and their
# companions are those of the run at knn-32 alone, byte for byte, although
# here each of them is written after larger problems, those of the earlier
# goals and of its own goal at knn-256: what a problem holds, and in which
# order, depends on nothing written before it.  The history is a real one:
# a problem at knn-256 holds more than 256 formulas $adef_, more symbols
# than a problem at knn-32 has, enough to make the tables of the writer
# grow.
require_status gen_history 0
mapfile -t entries < <(problem_entries knn-32 knn-256)
require_entries gen_history atp/problems "${entries[@]}"
for goal in "${translated[@]}"; do
  for ext in p prov meta; do
    file=atp/problems/knn-32/$goal.$ext
    cmp -s "$dir/gen/$file" "$dir/gen_history/$file" ||
      fail "gen_history ($file differs from the one of the run at knn-32 alone)"
  done
done
largest=0
for goal in "${translated[@]}"; do
  count=$(grep -cF "fof('\$adef_" "$dir/gen_history/atp/problems/knn-256/$goal.p" || true)
  ((count <= largest)) || largest=$count
done
((largest > 256)) ||
  fail "gen_history (at most $largest formulas \$adef_ in a problem at knn-256; expected more than 256)"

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
  mapfile -t entries < <(printf '%s.out\n' "${goals[@]}")
  require_entries "$run" out "${entries[@]}"
  require_one_line "$run" out/p01.out "Success p01"
  printf 'Success %s\n' "$sh_name" | cmp -s - "$dir/$run/out/$sh_name.out" ||
    fail "$run (out/$sh_name.out is not the line Success $sh_name)"
done

# census writes a row for every goal and nothing else, the same unintroduced
# and introduced.  A hypothesis is in a family only at its head, after the
# equations and the connectives are lowered; it counts at a constructor only
# when its index is constructor-headed after head reduction; and a data
# family that classify does not report as CRegular gives no data hypothesis.
zero_hyps=(hyp_pred=0 hyp_data=0 hyp_pred_at_ctor=0 hyp_data_at_ctor=0 hyp_single_ctor=0)
mapfile -t census_entries < <(printf '%s.tsv\n' "${goals[@]}")
for run in census census_intros; do
  require_status "$run" 0
  require_entries "$run" atp
  require_entries "$run" out
  require_entries "$run" census "${census_entries[@]}"
  require_census "$run" p01 families=spec_defs.ev ctor_headed_families=spec_defs.ev \
    hyp_pred=1 hyp_pred_at_ctor=1 hyp_data=0 hyp_single_ctor=0 errors=0
  require_census "$run" g05 families=spec_defs.fin hyp_data=1 hyp_data_at_ctor=1 errors=0
  require_census "$run" cen_vec families=spec_defs.vec hyp_pred=0 hyp_data=1 \
    hyp_data_at_ctor=1 compound_params=1 poly_pred_tyvar=0 errors=0
  require_census "$run" cen_bool families= "${zero_hyps[@]}" expanded_in_term_position=1 \
    poly_pred_tyvar=0 errors=0
  require_census "$run" cen_forall families=Corelib.Lists.ListDef.Forall hyp_pred=1 \
    hyp_pred_at_ctor=0 compound_params=0 poly_pred_tyvar=1 prop_as_type_param=0 errors=0
  require_census "$run" cen_forall_compound hyp_pred=1 compound_params=2 poly_pred_tyvar=0 \
    errors=0
  require_census "$run" cen_proplist families= "${zero_hyps[@]}" prop_as_type_param=1 \
    poly_pred_tyvar=0 compound_params=0 errors=0
  require_census "$run" cen_eq families= ctor_headed_families= "${zero_hyps[@]}" \
    compound_params=0 expanded_in_term_position=0 poly_pred_tyvar=0 prop_as_type_param=0 \
    errors=0
  require_census "$run" cen_ev_var families=spec_defs.ev hyp_pred=1 hyp_pred_at_ctor=0 \
    errors=0
  require_census "$run" cen_two families=hook_modes.two ctor_headed_families=hook_modes.two \
    "${zero_hyps[@]}" errors=0
  require_census "$run" cen_ev_add hyp_pred=1 hyp_pred_at_ctor=1 errors=0
  require_census "$run" cen_noninformative families= ctor_headed_families= "${zero_hyps[@]}" \
    errors=0
  # A goal whose context cannot be read gets a row with an error and no
  # count; an item that cannot be read is an error beside the other counts.
  require_census "$run" cen_evar families= "${zero_hyps[@]}" errors=1
  require_census "$run" cen_array families=spec_defs.ev hyp_pred=1 hyp_pred_at_ctor=1 errors=1
  # A family whose constructors cannot be read is one error and is still a
  # family, with no count that needs its constructors.
  require_census "$run" cen_unread_ctors families=hook_modes.arrfam ctor_headed_families= \
    "${zero_hyps[@]}" errors=1
done

# In every run that compiles the file, the options the hook fixes for its
# own work have after the hook the values the file set before it: the first
# value Test prints for each, in the proof after the hook, is that value.
for run in none gen gen_intros gen_history reconstr reconstr_intros check check_intros \
           prove prove_intros census census_intros; do
  select_section "$dir/$run/rocq.log" "Processing theorem " "opts_kept..."
  for line in "Current value of Hammer Predictions is 64" \
              'Current value of Hammer PredictMethod is "nbayes"' \
              "Hammer FilterProgram is off" "Hammer FilterClasses is off" \
              "Hammer FilterHurkens is off" "Hammer Blacklist is on"; do
    value=$(lines_with_prefix "${line% *} " | head -n 1)
    [ "$value" = "$line" ] ||
      fail "$run (after the hook of opts_kept: ${value:-no value}; expected: $line)"
  done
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
