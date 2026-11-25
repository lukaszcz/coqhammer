#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Compiles hook_modes.v once per run below, all runs at once, each in its own
# directory <dir>/<run>/, which holds the run's coqhammer.opt, the ATP outputs
# placed for it under atp/o/, what the hook writes (atp/problems/, out/,
# census/), rocq.log, the output of rocq c, and status, its exit status.  A
# run fails only when it cannot be set up; what rocq c did is for
# check-hook-modes.sh to judge.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
# shellcheck source=run-cases-lib.sh
. "$here/run-cases-lib.sh"

dir=$1
read -r -a coqc <<< "${COQC:-rocq c}"

# hook <run> <first line of coqhammer.opt> <COQHAMMER_HOOK_CELLS> <output>...
# sets up and compiles the run <run>, with no coqhammer.opt for the line "-",
# an empty one for the line "", and COQHAMMER_HOOK_CELLS unset for "-".  Each <output> is
# <prover>-<cell>/<lemma>=<file>, the file <file> of cores/ placed as the
# output of <prover> on <lemma> at <cell>.
hook() {
  local run=$1
  local opt=$2
  local cells=$3
  shift 3
  local run_dir=$dir/$run
  local output
  local -a cells_env=(-u COQHAMMER_HOOK_CELLS)
  mkdir "$run_dir"
  if [ -z "$opt" ]; then
    : > "$run_dir/coqhammer.opt"
  elif [ "$opt" != - ]; then
    printf '%s\n' "$opt" > "$run_dir/coqhammer.opt"
  fi
  for output in "$@"; do
    mkdir -p "$run_dir/atp/o/${output%%/*}"
    cp "$here/cores/${output#*=}" "$run_dir/atp/o/${output%%=*}.p"
  done
  if [ "$cells" != - ]; then
    cells_env=("COQHAMMER_HOOK_CELLS=$cells")
  fi
  local status=0
  (cd "$run_dir" &&
     env "${cells_env[@]}" "${coqc[@]}" -Q "$here" "" -o hook_modes.vo \
       "$here/hook_modes.v" > rocq.log 2>&1) || status=$?
  echo "$status" > "$run_dir/status"
}

run() {
  case $1 in
    none) hook none - - ;;
    gen) hook gen gen-atp knn-32 ;;
    gen_intros) hook gen_intros "gen-atp intros" "knn-64 knn-32" ;;
    gen_history) hook gen_history gen-atp "knn-256 knn-32" ;;
    reconstr)
      hook reconstr reconstr - \
        vampire-knn-32/g05=g05-vampire.out \
        eprover-knn-32/g05=g05-eprover.contradictory.out \
        eprover-knn-64/g05=g05-eprover.timeout.out ;;
    reconstr_intros)
      hook reconstr_intros "reconstr intros" "knn-32 knn-64" \
        cvc4-knn-32/p01=p01-introduced.out \
        cvc4-knn-64/p01=p01-introduced-unnamed.out \
        cvc4-knn-128/p01=p01-introduced.out ;;
    check) hook check check - ;;
    check_intros) hook check_intros "check intros" - ;;
    prove) hook prove prove - ;;
    prove_intros) hook prove_intros "prove intros" - ;;
    census) hook census census - ;;
    census_intros) hook census_intros "census intros" - ;;
    bad_cell) hook bad_cell gen-atp "knn-32 knn-33" ;;
    bad_line) hook bad_line "gen-atp intros now" - ;;
    empty_opt) hook empty_opt "" - ;;
    *) echo "unknown run $1"; return 1 ;;
  esac
}

run_each_at_once "hook_modes run" run \
  none gen gen_intros gen_history reconstr reconstr_intros check check_intros \
  prove prove_intros census census_intros bad_cell bad_line empty_opt
