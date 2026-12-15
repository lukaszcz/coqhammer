#!/bin/bash
# Compiles hook_modes.v once per configuration of hammer_hook, each in its own
# directory with its coqhammer.opt and the ATP outputs it replays, and checks
# what the hook wrote.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
read -r -a coqc <<< "${COQC:-rocq c}"
dir=$(mktemp -d "${TMPDIR:-/tmp}/coqhammer-hook.XXXXXX")
trap 'rm -rf "$dir"' EXIT
status=0
fail() { echo "hook_modes assertion FAILED: $run: $*" >&2; status=1; }

# hook <run> <first line of coqhammer.opt, - for none>
#   <prover>-<selector>-<count>/<lemma>=<core>...
hook() {
  run=$1
  mkdir "$dir/$run"
  [ "$2" = - ] || printf '%s\n' "$2" > "$dir/$run/coqhammer.opt"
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
line() { [ "$(cat "$dir/$run/$1" 2>/dev/null)" = "$2" ] || fail "$1 is not: $2"; }
starts() { [[ $(cat "$dir/$run/$1" 2>/dev/null) == "$2"* ]] || fail "$1 does not start with: $2"; }
logs() { grep -qF -- "$1" "$dir/$run/log" || fail "no message: $1"; }
ok() { [ "$rc" -eq 0 ] || { cat "$dir/$run/log"; fail "rocq c failed"; }; }
nothing() { [ -z "$(ls "$dir/$run" | grep -v '^log$\|^coqhammer.opt$\|^hook_modes\.\|^\.')" ] || fail "wrote files"; }

hook none -; ok; logs "Warning: coqhammer.opt: No such file or directory"; nothing
hook check check; ok; nothing
hook gen-atp gen-atp; ok
for cell in knn-32 knn-64 knn-128 knn-256 knn-1024 nbayes-32 nbayes-64 nbayes-128 nbayes-256 nbayes-1024; do
  has atp/problems/$cell/p01.p; has atp/problems/$cell/p01.meta
  has atp/problems/$cell/g05.p; has atp/problems/$cell/g05.meta
done
hook reconstr reconstr \
  eprover-knn-32/g05=g05-eprover.contradictory.out eprover-knn-64/g05=g05-eprover.timeout.out; ok
starts out/eprover-knn-32/g05.out "Success g05 eprover-knn-32 "
[ ! -e "$dir/$run/out/eprover-knn-64/g05.out" ] || fail "a Timeout output replayed"
hook prove prove; ok; line out/g05.out "Success g05"
hook bad_line "gen-atp now"
logs 'Unknown mode "gen-atp now" in coqhammer.opt; expected one of: check, gen-atp, reconstr, prove.'
exit $status
