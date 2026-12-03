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
# which cannot be translated, is in a hypothesis of cen_array and of
# cen_unread_eq and in a constructor of the family of the hypothesis of
# cen_unread_ctors.
goals=(p01 g05 cen_vec cen_bool cen_forall cen_forall_compound cen_proplist
       cen_eq cen_ev_var cen_two cen_ev_add cen_noninformative "$sh_name" opts_kept
       cen_ev_rules cen_fin_fact cen_mutual cen_computed cen_work cen_evar
       cen_array cen_unread_eq cen_unread_ctors)
translated=("${goals[@]:0:19}")

# The calls of the hook of the lemmas trace_* (see run-hook-modes.sh).
trace_goals=(trace_default trace_switched trace_conservative)
trace_calls=$((3 * ${#trace_goals[@]}))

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
census_header+=$'\tfamily_covers\tlocal_facts\tmutual_blocks\tspec_errors'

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
warning='Warning: coqhammer.opt: No such file or directory'
[ "$(grep -cxF "$warning" "$dir/none/rocq.log")" = \
  $((${#goals[@]} + trace_calls)) ] ||
  fail "none (expected a warning about the missing coqhammer.opt for each call)"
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
  require_line_matching "gen_intros $cell: the conjecture is an atom over cn" \
    "fof('_HAMMER_GOAL', conjecture, " "$atom_over_n"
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
  # The second set.  The cover of ev has three leaves below the root, two
  # rules emitted and the one at O omitted, which says nothing; it is the
  # same in both charging modes.  Of the emitted rules, the one at
  # S (S k) solves the field n of evSS by k.  A block of two fixpoints,
  # each a constant.
  ev_cover='spec_defs.ev|eligible=yes|sort=prop|leaves=3|survivors=1/0/1'
  ev_cover+='|emitted=2|omitted=says nothing:1|stops=-|weaker=0|solved=1'
  ev_cover+='|differ=no|emitted1=2|size1=30|emitted0=2|size0=30|refused1=0'
  ev_cover+='|refused0=0'
  require_census "$run" cen_ev_rules families=spec_defs.ev \
    "family_covers=$ev_cover" mutual_blocks= spec_errors=0
  # The rule of Kc at S (S k) solves n by S k and states the guard of x at
  # Tn (S k): a guard that a computation at the solution might strengthen.
  # The rule at S O, which would solve n by O, says nothing.
  kc_cover='hook_modes.Kc|eligible=yes|sort=prop|leaves=3|survivors=0/2/1'
  kc_cover+='|emitted=2|omitted=says nothing:1|stops=-|weaker=1|solved=1'
  kc_cover+='|differ=no|emitted1=2|size1=38|emitted0=2|size0=38|refused1=0'
  kc_cover+='|refused0=0'
  require_census "$run" cen_computed families=hook_modes.Kc \
    "family_covers=$kc_cover" spec_errors=0
  # The work stopped before the root of ev was visited: the root is the
  # only leaf, no leaf is below it, and the stop is reported.
  work_cover='spec_defs.ev|eligible=yes|sort=prop|leaves=0|survivors=-'
  work_cover+='|emitted=0|omitted=-|stops=work:1|weaker=0|solved=0'
  work_cover+='|differ=no|emitted1=0|size1=0|emitted0=0|size0=0|refused1=0'
  work_cover+='|refused0=0'
  require_census "$run" cen_work "family_covers=$work_cover" spec_errors=0
  block='hook_modes.even_b/hook_modes.odd_b|components=2|with=2|without=0'
  require_census "$run" cen_mutual family_covers= "mutual_blocks=$block" \
    spec_errors=0
  require_census "$run" cen_evar family_covers= local_facts= mutual_blocks= \
    spec_errors=1
  # A local assumption whose type cannot be converted: the local equalities,
  # which every hypothesis in a family reads, cannot be read, so each such
  # hypothesis is an error and is not decided, as no problem of the goal is
  # written; e is an error of its own translation, and a, in no family, is
  # decided.  The cover of ev is read as for any goal.
  unread_a='a|family=-|record=none|reason=not a family|layers=-|equalities=-'
  require_census "$run" cen_array "family_covers=$ev_cover" \
    "local_facts=e|record=-,$unread_a,h|record=-" mutual_blocks= spec_errors=2
  require_census "$run" cen_unread_eq families=spec_defs.ev hyp_pred=2 \
    hyp_pred_at_ctor=2 errors=1 "family_covers=$ev_cover" \
    "local_facts=g|record=-,e|record=-,$unread_a,h|record=-" mutual_blocks= \
    spec_errors=3
  # The cover of arrfam cannot be read in either charging mode.
  require_census "$run" cen_unread_ctors family_covers= mutual_blocks=
done
require_census census cen_unread_ctors local_facts= spec_errors=2
require_census census_intros cen_unread_ctors "local_facts=H|record=-" \
  spec_errors=3
# A hypothesis of the context has a local fact; a binder of the statement
# is a hypothesis only once intros makes it one.
fin_fact='family=spec_defs.fin|record=full|reason=|layers=1|equalities=-'
no_index='family=-|record=none|reason=no index|layers=-|equalities=-'
require_census census g05 "local_facts=x|$fin_fact"
require_census census cen_fin_fact local_facts= spec_errors=0
require_census census_intros cen_fin_fact \
  "local_facts=h|$fin_fact,n|$no_index" spec_errors=0

# In every run that compiles the file, the options the hook fixes for its
# own work have after the hook the values the file set before it: the first
# value Test prints for each, in the proof after the hook, is that value.
for run in none gen gen_intros gen_history reconstr reconstr_intros check check_intros \
           prove prove_intros census census_intros census_trace; do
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

# A census changes no problem of gen-atp after it in the process: each
# problem of the lemmas trace_* and its companions are the same, byte for
# byte, before and after the census: with the switches of the pattern rules
# and the local facts unset, with the file setting them and the emitted
# charging mode, and with the file setting them and the conservative mode.
# The problem of trace_switched has the rule of Side that only the emitted
# mode admits and the local facts of its hypotheses; that of
# trace_conservative has the local facts and not that rule, which a census
# that left the emitted mode it reads last would add; that of trace_default
# has neither.  The file's values hold after the hook.
require_status census_trace 0
require_entries census_trace atp
require_entries census_trace census
for goal in "${trace_goals[@]}"; do
  for ext in p prov meta; do
    file=atp/problems/knn-32/$goal.$ext
    in_file census_trace "trace/before/$file"
    before=$out
    in_file census_trace "trace/after/$file"
    cmp -s "$before" "$out" ||
      fail "census_trace ($file differs before and after the census)"
  done
  in_file census_trace "trace/census/census/$goal.tsv"
done
side_rule="fof('\$_inversion_hook_modes.Side\$"
for goal in trace_switched trace_conservative; do
  in_file census_trace "trace/before/atp/problems/knn-32/$goal.p"
  require_line "census_trace $goal: the fact of h" \
    "fof('\$_hinv_h\$spec_defs.fin', axiom, "
  require_line "census_trace $goal: the fact of s" \
    "fof('\$_hinv_s\$hook_modes.Side', axiom, "
done
in_file census_trace trace/before/atp/problems/knn-32/trace_switched.p
require_line "census_trace: the rule of Side" "${side_rule}1', axiom, "
in_file census_trace trace/before/atp/problems/knn-32/trace_conservative.p
forbid_line "census_trace: no rule of Side, conservative" "${side_rule}1'"
in_file census_trace trace/before/atp/problems/knn-32/trace_default.p
forbid_line "census_trace: no rule of Side" "$side_rule"
forbid_line "census_trace: no local fact" "fof('\$_hinv_"
# The census of trace_switched reads the cover of Side at the emitted
# mode the file set, and that of trace_conservative at the conservative
# one, which refuses the split that the emitted one admits.  The rules of
# fin solve the field n of each constructor at S k.
side_cover='hook_modes.Side|eligible=yes|sort=prop|leaves=2|survivors=0/1'
side_cover+='|emitted=1|omitted=recursion:1|stops=-|weaker=0|solved=0'
side_cover+='|differ=yes|emitted1=0|size1=0|emitted0=1|size0=9|refused1=1'
side_cover+='|refused0=0'
fin_cover='spec_defs.fin|eligible=yes|sort=data|leaves=2|survivors=0/2'
fin_cover+='|emitted=2|omitted=-|stops=-|weaker=0|solved=2|differ=no'
fin_cover+='|emitted1=2|size1=62|emitted0=2|size0=62|refused1=0|refused0=0'
require_census census_trace/trace/census trace_switched \
  "family_covers=$side_cover,$fin_cover" spec_errors=0
side_cover='hook_modes.Side|eligible=yes|sort=prop|leaves=0|survivors=-'
side_cover+='|emitted=0|omitted=-|stops=size:1|weaker=0|solved=0'
side_cover+='|differ=yes|emitted1=0|size1=0|emitted0=1|size0=9|refused1=1'
side_cover+='|refused0=0'
require_census census_trace/trace/census trace_conservative \
  "family_covers=$side_cover,$fin_cover" spec_errors=0
out=$dir/census_trace/rocq.log
# The lines of the log after the hook of the lemma <goal>.
after_hook() {
  awk -v goal="$1" '$0 ~ "^Processing theorem " goal "[.]" { seen = 1 } seen' \
    "$out"
}
switched=$(after_hook trace_switched)
for line in "Hammer PredicatePatternRules is on" \
            "Hammer DataPatternRules is on" "Hammer LocalFacts is on"; do
  grep -qxF "$line" <<< "$switched" ||
    fail "census_trace (after the hook: no line $line)"
done
for pair in trace_switched=0 trace_conservative=1; do
  limits=$(after_hook "${pair%=*}" | grep -m 1 '^spec limits: ' || true)
  [[ $limits == *" charge_skipped=${pair#*=} "* ]] ||
    fail "census_trace (after the hook of ${pair%=*}: ${limits:-no limits}; \
expected charge_skipped=${pair#*=})"
done
# The counts of Hammer_spec_stats that trace_switched takes after the
# problem before the census and after the problem after it are equal and
# not zero: the census leaves the counts as it found them.
mapfile -t stats < <(after_hook trace_switched |
                       grep -E '^covers=[0-9]+ hyp_templates=[0-9]+$' |
                       head -n 2)
[ "${#stats[@]}" = 2 ] ||
  fail "census_trace (trace_switched: ${#stats[@]} lines of counts; expected 2)"
[ "${stats[0]}" = "${stats[1]}" ] ||
  fail "census_trace (trace_switched: counts ${stats[1]} after the census; \
expected ${stats[0]}, as before it)"
[[ ${stats[0]} =~ ^covers=[1-9][0-9]*\ hyp_templates=[1-9][0-9]*$ ]] ||
  fail "census_trace (trace_switched: counts ${stats[0]}; expected some of each)"

# A census writes nothing to the decision log: the run census, all of whose
# calls are censuses, leaves none, although the census decides the local
# facts of g05 and others; in the run census_trace, the line of each
# hypothesis of the lemmas trace_* with the local facts switched on is
# written once by each gen-atp, before and after the census, and not by
# the census.
[ ! -s "$dir/census/decisions.log" ] ||
  fail "census (the decision log has $(wc -l < "$dir/census/decisions.log") \
lines; expected none)"
for hyp in h n s x y; do
  count=$(grep -c "^local_fact"$'\t'"$hyp"$'\t' \
            "$dir/census_trace/decisions.log" || true)
  [ "$count" = 4 ] ||
    fail "census_trace (the decision log has $count lines of $hyp; \
expected 4)"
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
