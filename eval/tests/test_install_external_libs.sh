#!/usr/bin/env bash
# install-external-libs.sh must never change the Rocq of the switch.  A stub
# opam replays plans, among them the one a real opam produced when
# rocq-equations was installed with nothing held, and records every call.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT HUP INT TERM

fail() { echo "install-external-libs test FAILED: $*" >&2; exit 1; }

mkdir -p "$tmp/bin"

cat > "$tmp/bin/opam" <<'STUB'
#!/usr/bin/env bash
set -eu
state=$STUB_STATE
printf '%s\n' "$*" >> "$state/calls.log"
case "$1" in
  var)
    [ "$2" = prefix ] && echo "$STUB_PREFIX" ;;
  list)
    pkg=${!#}
    if [ -f "$state/installed/$pkg" ]; then cat "$state/installed/$pkg"; fi ;;
  repo|repository)
    case "$2" in
      list)
        case " $* " in
          *" --short "*) awk '{ print $1 }' "$state/repos" ;;
          *) cat "$state/repos" ;;
        esac ;;
      add)
        name=$3
        url=$(awk -v name="$name" '$1 == name { print $2 }' "$state/repos")
        case "${4:-}" in --*|"") ;; *) url=$4 ;; esac
        case " $* " in
          *" --rank=-1 "*)
            awk -v name="$name" '$1 != name' "$state/repos" > "$state/repos.new"
            echo "$name $url" >> "$state/repos.new"
            mv "$state/repos.new" "$state/repos" ;;
          *)
            awk -v name="$name" '$1 != name' "$state/repos" > "$state/repos.new"
            { echo "$name $url"; cat "$state/repos.new"; } > "$state/repos"
            rm -f "$state/repos.new" ;;
        esac ;;
    esac ;;
  pin)
    case "$2" in
      list) if [ -f "$state/pins" ]; then cat "$state/pins"; fi ;;
      add) echo "rocq-equations.dev git ${!#}" >> "$state/pins" ;;
    esac ;;
  install)
    if [ "$2" = --show-actions ]; then
      cat "$state/plan"
      exit "${STUB_PLAN_EXIT:-0}"
    fi
    for arg in "${@:2}"; do
      case "$arg" in
        -*) ;;
        *.*) echo "${arg#*.}" > "$state/installed/${arg%%.*}" ;;
        *) echo dev > "$state/installed/$arg" ;;
      esac
    done
    if [ -n "${STUB_BREAK_HOLD:-}" ]; then echo 9.3.0 > "$state/installed/rocq-core"; fi ;;
  exec) ;;
esac
STUB

cat > "$tmp/bin/git" <<'STUB'
#!/usr/bin/env bash
case " $* " in
  *" rev-parse HEAD "*) echo c4e99d8953cee0396a391fe017204bbc2af1fb88 ;;
esac
STUB
chmod +x "$tmp/bin/opam" "$tmp/bin/git"

HELD="rocq-core.9.2.0 rocq-runtime.9.2.0 rocq-stdlib.9.2.0 dune.3.23.1"

# setup NAME: a 9.2 switch with the default repository only.
setup() {
  root="$tmp/$1"
  state="$root/state"
  mkdir -p "$root/repo/eval/_external/Coq-Equations/.git" "$root/repo/_opam" "$state/installed"
  cp "$SCRIPT_DIR/../install-external-libs.sh" "$root/repo/eval/"
  echo 9.2.0 > "$state/installed/rocq-core"
  echo 9.2.0 > "$state/installed/rocq-runtime"
  echo 9.2.0 > "$state/installed/rocq-stdlib"
  echo 3.23.1 > "$state/installed/dune"
  echo "default https://opam.ocaml.org" > "$state/repos"
  : > "$state/calls.log"
}

# run_installer [ARGS]: status in $status, combined output in $state/output.
run_installer() {
  status=0
  PATH="$tmp/bin:$PATH" STUB_STATE="$state" STUB_PREFIX="$root/repo/_opam" \
    COQHAMMER_OPAM_SWITCH="$root/repo" \
    bash "$root/repo/eval/install-external-libs.sh" "$@" > "$state/output" 2>&1 || status=$?
}

installs() { grep -c '^install -y ' "$state/calls.log" || true; }

expect_refusal() {
  [ "$status" -ne 0 ] || { cat "$state/output" >&2; fail "$1: the installer did not refuse"; }
  [ "$(installs)" -eq 0 ] || { cat "$state/calls.log" >&2; fail "$1: something was installed"; }
  grep -F "$2" "$state/output" >/dev/null || { cat "$state/output" >&2; fail "$1: no mention of '$2'"; }
  [ "$(cat "$state/installed/rocq-core")" = 9.2.0 ] || fail "$1: rocq-core changed"
}

# 1. A plan that only adds packages: everything is installed, with the four
#    packages held in every install, and the pin registered without action.
setup clean
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== install 1 package
  - install rocq-stdpp 1.13.0
PLAN
run_installer
[ "$status" -eq 0 ] || { cat "$state/output" >&2; fail "clean plan: exit $status"; }
[ "$(installs)" -eq 3 ] || { cat "$state/calls.log" >&2; fail "clean plan: expected three installs"; }
while IFS= read -r call; do
  for spec in $HELD; do
    case " $call " in
      *" $spec "*) ;;
      *) fail "clean plan: '$call' does not hold $spec" ;;
    esac
  done
done < <(grep '^install ' "$state/calls.log")
grep -F -x "pin add -n -y rocq-equations git+file://$root/repo/eval/_external/Coq-Equations#HEAD" \
  "$state/calls.log" >/dev/null || fail "clean plan: the pin was not registered with -n"
if grep '^pin add ' "$state/calls.log" | grep -v '^pin add -n ' >/dev/null; then
  fail "clean plan: a pin was added without -n, which installs with nothing held"
fi
grep -F -x "repo add rocq-released https://rocq-prover.org/opam/released --rank=-1" \
  "$state/calls.log" >/dev/null || fail "clean plan: the released repository was not ranked last"
[ "$(cat "$state/installed/rocq-stdpp")" = 1.13.0 ] || fail "clean plan: rocq-stdpp not installed"
[ "$(cat "$state/installed/rocq-color")" = 1.8.6 ] || fail "clean plan: rocq-color not installed"
[ "$(cat "$state/installed/rocq-equations")" = dev ] || fail "clean plan: rocq-equations not installed"

# 2. The plan opam 2.5.1 made on 2026-11-23 for an unconstrained install of
#    rocq-equations in a 9.2 switch.
setup upgrade
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== recompile 1 package
  - recompile rocq-stdlib             9.2.0            [uses rocq-core]
=== upgrade 3 packages
  - upgrade   dune                    3.23.1 to 3.25.0 [required by rocq-equations]
  - upgrade   rocq-core               9.2.0 to 9.3.0   [uses dune]
  - upgrade   rocq-runtime            9.2.0 to 9.3.0   [uses dune]
=== install 3 packages
  - install   coq-core                9.3.0            [required by rocq-equations]
  - install   ppx_optcomp             v0.17.1          [required by rocq-equations]
  - install   rocq-equations          dev (pinned)
PLAN
run_installer
expect_refusal "upgrade plan" "upgrade   rocq-core"

# 3. A rebuild of the installed Stdlib at the same version, which is what the
#    released repository causes when it is ranked before the default one.
setup recompile
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== recompile 1 package
  - recompile rocq-stdlib  9.2.0
=== install 2 packages
  - install   rocq-bignums 9.0.0+rocq9.2 [required by rocq-color]
  - install   rocq-stdpp   1.13.0
PLAN
run_installer
expect_refusal "recompile plan" "recompile rocq-stdlib"

# 4. A plan in a format the installer does not read is refused, not trusted.
setup unreadable
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== install 1 package
  * rocq-stdpp 1.13.0
PLAN
run_installer
expect_refusal "unreadable plan" "cannot read opam's plan"

# 5. No solution with the versions held.
setup conflict
cat > "$state/plan" <<'PLAN'
[ERROR] Package conflict!
  * No agreement on the version of rocq-runtime:
PLAN
STUB_PLAN_EXIT=20 run_installer
expect_refusal "conflict" "no way to install"

# 6. If a held package changes all the same, the installer stops and says so.
setup broken
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== install 1 package
  - install rocq-stdpp 1.13.0
PLAN
STUB_BREAK_HOLD=1 run_installer
[ "$status" -ne 0 ] || fail "broken hold: the installer did not stop"
[ "$(installs)" -eq 1 ] || fail "broken hold: the installer went on installing"
grep -F "rocq-core changed from 9.2.0 to 9.3.0" "$state/output" >/dev/null ||
  { cat "$state/output" >&2; fail "broken hold: the change was not reported"; }

# 7. --dry-run changes nothing.
setup dry
: > "$state/plan"
run_installer --dry-run
[ "$status" -eq 0 ] || { cat "$state/output" >&2; fail "dry run: exit $status"; }
if grep -E '^(install|pin add|repo add|repo set-url|exec) ' "$state/calls.log" >/dev/null; then
  cat "$state/calls.log" >&2
  fail "dry run: opam was asked to change something"
fi

# 8. A released repository that is already attached before the default one is
#    moved last.
setup ranked
echo "rocq-released https://rocq-prover.org/opam/released" > "$state/repos"
echo "default https://opam.ocaml.org" >> "$state/repos"
cat > "$state/plan" <<'PLAN'
The following actions would be performed:
=== install 1 package
  - install rocq-stdpp 1.13.0
PLAN
run_installer
[ "$status" -eq 0 ] || { cat "$state/output" >&2; fail "ranked repository: exit $status"; }
[ "$(tail -1 "$state/repos" | awk '{ print $1 }')" = rocq-released ] ||
  fail "ranked repository: the released repository was not moved last"

echo "install-external-libs test passed"
