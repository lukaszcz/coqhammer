#!/bin/bash
# Compiles hook_modes.v once per configuration of hammer_hook, each in its own
# directory with its coqhammer.opt and the ATP outputs it replays, and checks
# what the hook wrote.  On success the hook_modes.vo of the last run is copied
# here, the stamp of the Makefile target.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
read -r -a coqc <<< "${COQC:-rocq c}"
dir=$(mktemp -d "${TMPDIR:-/tmp}/coqhammer-hook.XXXXXX")
trap 'rm -rf "$dir"' EXIT
status=0
fail() { echo "hook_modes assertion FAILED: $run: $*" >&2; status=1; }

# hook <run> <coqhammer.opt>
#   <prover>-<selector>-<count>/<lemma>=<core>...
hook() {
  run=$1
  mkdir "$dir/$run"
  printf '%s\n' "$2" > "$dir/$run/coqhammer.opt"
  local output
  shift 2
  for output in "$@"; do
    mkdir -p "$dir/$run/atp/o/${output%%/*}"
    cp "$here/cores/${output#*=}" "$dir/$run/atp/o/${output%%=*}.p"
  done
  (cd "$dir/$run" &&
     "${coqc[@]}" -Q "$here" "" -o hook_modes.vo "$here/hook_modes.v" > log 2>&1) && rc=0 || rc=$?
}
has() { [ -f "$dir/$run/$1" ] || fail "no $1"; }
starts() { [[ $(cat "$dir/$run/$1" 2>/dev/null) == "$2"* ]] || fail "$1 does not start with: $2"; }
ok() { [ "$rc" -eq 0 ] || { cat "$dir/$run/log"; fail "rocq c failed"; }; }

# The full grid of premise settings, and the settings of the second line, of
# which knn-48 is not in the grid.
hook grid gen-atp; ok
for cell in {knn,nbayes}-{32,64,128,256,1024}; do
  has atp/problems/$cell/p01.p; has atp/problems/$cell/g05.p
done
hook gen-atp $'gen-atp\nknn-48 nbayes-32'; ok
[ "$(cd "$dir/$run/atp/problems" && echo *)" = "knn-48 nbayes-32" ] || fail "problems of other settings"
has atp/problems/knn-48/g05.p; has atp/problems/nbayes-32/g05.smt2
hook reconstr $'reconstr\nknn-48 knn-64' \
  eprover-knn-48/g05=g05-eprover.contradictory.out eprover-knn-64/g05=g05-eprover.timeout.out; ok
starts out/eprover-knn-48/g05.out "Success g05 eprover-knn-48 "
[ ! -e "$dir/$run/out/eprover-knn-64/g05.out" ] || fail "a Timeout output replayed"
[ "$status" -ne 0 ] || cp "$dir/$run/hook_modes.vo" "$here/hook_modes.vo"
exit $status
