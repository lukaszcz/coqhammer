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

# hook <run> <first line of coqhammer.opt, - for none> <cells, - for unset>
#   <prover>-<cell>/<lemma>=<core>...
hook() {
  run=$1
  mkdir "$dir/$run"
  [ "$2" = - ] || printf '%s\n' "$2" > "$dir/$run/coqhammer.opt"
  local output
  local -a cells=()
  [ "$3" = - ] || cells=("COQHAMMER_HOOK_CELLS=$3")
  shift 3
  for output in "$@"; do
    mkdir -p "$dir/$run/atp/o/${output%%/*}"
    cp "$here/cores/${output#*=}" "$dir/$run/atp/o/${output%%=*}.p"
  done
  (cd "$dir/$run" && env -u COQHAMMER_HOOK_CELLS "${cells[@]}" \
     "${coqc[@]}" -Q "$here" "" -o hook_modes.vo "$here/hook_modes.v" > log 2>&1) && rc=0 || rc=$?
}
has() { [ -f "$dir/$run/$1" ] || fail "no $1"; }
line() { [ "$(cat "$dir/$run/$1" 2>/dev/null)" = "$2" ] || fail "$1 is not: $2"; }
starts() { [[ $(cat "$dir/$run/$1" 2>/dev/null) == "$2"* ]] || fail "$1 does not start with: $2"; }
logs() { grep -qF -- "$1" "$dir/$run/log" || fail "no message: $1"; }
ok() { [ "$rc" -eq 0 ] || { cat "$dir/$run/log"; fail "rocq c failed"; }; }
nothing() { [ -z "$(ls "$dir/$run" | grep -v '^log$\|^coqhammer.opt$\|^hook_modes\.\|^\.')" ] || fail "wrote files"; }

hook none - -; ok; logs "Warning: coqhammer.opt: No such file or directory"; nothing
hook check check -; ok; nothing
for mode in gen-atp "gen-atp intros"; do
  hook "${mode// /_}" "$mode" knn-32; ok
  has atp/problems/knn-32/p01.p; has atp/problems/knn-32/p01.prov; has atp/problems/knn-32/g05.meta
done
grep -q "^fof('\$_typeof_n'" "$dir/gen-atp_intros/atp/problems/knn-32/p01.p" || fail "the introduced n"
grep -q "^fof('\$_typeof_n'" "$dir/gen-atp/atp/problems/knn-32/p01.p" && fail "n introduced without intros"
hook reconstr reconstr "knn-32 knn-64" \
  eprover-knn-32/g05=g05-eprover.contradictory.out eprover-knn-64/g05=g05-eprover.timeout.out; ok
starts out/eprover-knn-32/g05.out "Success g05 eprover-knn-32 "
[ ! -e "$dir/$run/out/eprover-knn-64/g05.out" ] || fail "a Timeout output replayed"
hook reconstr_intros "reconstr intros" knn-32 cvc4-knn-32/p01=p01-introduced.out; ok
starts out/cvc4-knn-32/p01.out "Success p01 cvc4-knn-32 "
hook prove prove -; ok; line out/g05.out "Success g05"
hook census census -; ok
[ "$(wc -l < "$dir/$run/census/g05.tsv")" -eq 2 ] && [ "$(sed -n '2s/\t.*//p' "$dir/$run/census/g05.tsv")" = g05 ] ||
  fail "census/g05.tsv is not a header and the row of g05"
hook bad_line "gen-atp intros now" -
logs 'Malformed first line of coqhammer.opt: "gen-atp intros now"; expected "<mode>" or "<mode> intros".'
hook bad_cell gen-atp "knn-32 knn-33"
logs "Invalid cell knn-33 in COQHAMMER_HOOK_CELLS; expected one of: "
exit $status
