#!/usr/bin/env bash
# Install the external Rocq libraries the full extraction corpora depend on into
# the active opam switch, and build the Coq-Equations checkout that the
# equations-examples corpus reads.
#
# Corpora and what they need (see run-confirmation-grid.sh):
#   stdpp             -> rocq-stdpp        (installed into the switch)
#   color-vector      -> rocq-color        (installed into the switch)
#   external-equations-> rocq-equations    (installed into the switch)
#   equations-examples-> eval/_external/Coq-Equations/_build/default/examples
#
# rocq-equations is pinned to the local checkout, so one checkout serves both
# the installed library and the examples corpus.  Stdlib ships with rocq-core;
# it is not installed here.
#
# The pinned versions match eval/artifacts/extraction-confirmation/provenance.env
# (commit bf435563).  The script is idempotent: it skips a package already
# installed at the pinned version and a checkout already at the pinned commit.
#
# It never changes the Rocq of the switch.  Every install names rocq-core,
# rocq-runtime, rocq-stdlib and dune at their installed versions and is preceded
# by a simulation of the same command; a plan that would upgrade, downgrade,
# rebuild or remove one of them is refused before anything is installed.
#
# Usage: ./install-external-libs.sh [--dry-run]
set -euo pipefail

# --- pinned versions -------------------------------------------------------
STDPP_VERSION=1.13.0
COLOR_VERSION=1.8.6
EQUATIONS_REPO=https://github.com/mattam82/Coq-Equations.git
# v1.3.2-9.2-5-gc4e99d8 -- builds against rocq-core 9.2.
EQUATIONS_COMMIT=c4e99d8953cee0396a391fe017204bbc2af1fb88
RELEASED_REPO_NAME=rocq-released
RELEASED_REPO_URL=https://rocq-prover.org/opam/released

dry_run=false
case "${1:-}" in
  --dry-run) dry_run=true ;;
  -h|--help)
    sed -n '2,25p' "$0" | sed 's/^# \{0,1\}//'
    exit 0 ;;
  "" ) ;;
  * ) echo "Unknown option: $1" >&2; exit 2 ;;
esac

eval_dir=$(cd "$(dirname "$0")" && pwd)
checkout="$eval_dir/_external/Coq-Equations"

log() { printf '[install-external-libs] %s\n' "$*"; }
run() {
  if [ "$dry_run" = true ]; then
    printf '[dry-run] %s\n' "$*"
  else
    log "+ $*"
    "$@"
  fi
}

command -v opam >/dev/null 2>&1 || { echo "opam not found on PATH" >&2; exit 1; }
command -v git  >/dev/null 2>&1 || { echo "git not found on PATH" >&2; exit 1; }

repo_root=$(cd "$eval_dir/.." && pwd)
expected_switch="${COQHAMMER_OPAM_SWITCH:-$repo_root}"
expected_prefix="$expected_switch/_opam"

prefix=$(opam var prefix 2>/dev/null || true)
[ -n "$prefix" ] || { echo "No active opam switch (opam var prefix is empty)." >&2; exit 1; }
if ! [ "$prefix" -ef "$expected_prefix" ]; then
  echo "Active opam switch prefix ($prefix) is not the repository-local switch" >&2
  echo "($expected_prefix); refusing to install into the wrong switch." >&2
  echo "Select the repository-local switch first, e.g.:" >&2
  echo "  eval \$(opam env --switch=\"$expected_switch\" --set-switch)" >&2
  echo "(override the expected switch dir with COQHAMMER_OPAM_SWITCH)." >&2
  exit 1
fi
log "target switch prefix: $prefix"

installed_version() {
  opam list --installed --short --columns=version "$1" 2>/dev/null | head -1
}

# --- the packages this script must not change -------------------------------
# An `opam install` or `opam pin add` with no constraint lets the solver upgrade
# whatever it likes.  With Rocq 9.3 and dune 3.25 in the default repository,
# installing rocq-equations that way moved a 9.2 switch to both, and the pinned
# Equations commit then failed to build: dune 3.24 dropped the `coq` extension
# it uses.  So every install below names these packages at their installed
# versions, which the solver has to keep, and is preceded by a simulation that
# must not rebuild them either.
HELD_PACKAGES="rocq-core rocq-runtime rocq-stdlib dune"

held_specs=()
for held_pkg in $HELD_PACKAGES; do
  held_version=$(installed_version "$held_pkg")
  if [ -z "$held_version" ]; then
    echo "$held_pkg is not installed in $prefix; install Rocq before the external libraries." >&2
    exit 1
  fi
  held_specs+=("$held_pkg.$held_version")
done
log "holding ${held_specs[*]}"

# The action lines of a plan that touch a held package.  With OPAMUTF8=never an
# action line reads "  - <action> <package> <version> ...".
held_actions() {
  awk -v held="$HELD_PACKAGES" '
    BEGIN { n = split(held, names, " "); for (i = 1; i <= n; i++) is_held[names[i]] = 1 }
    $1 == "-" && ($3 in is_held) { print }'
}

refuse_plan() {
  local what="$1" plan="$2" reason="$3"
  printf '%s\n' "$plan" >&2
  echo "Refusing to install $what: $reason" >&2
  echo "Nothing was installed.  Held: ${held_specs[*]}." >&2
  exit 1
}

check_held_unchanged() {
  local spec pkg now
  for spec in "${held_specs[@]}"; do
    pkg=${spec%%.*}
    now=$(installed_version "$pkg")
    if [ "$pkg.$now" != "$spec" ]; then
      echo "$pkg changed from ${spec#*.} to ${now:-nothing} although its version was held." >&2
      echo "Restore the switch from the state opam saved before the install:" >&2
      echo "  opam switch import $prefix/.opam-switch/backup/<latest>.export" >&2
      exit 1
    fi
  done
}

# Install the given packages with the held ones kept exactly as they are.
guarded_install() {
  local plan touched announced listed
  if [ "$dry_run" = true ]; then
    printf '[dry-run] opam install -y %s %s (after a simulation that must leave %s alone)\n' \
      "$*" "${held_specs[*]}" "$HELD_PACKAGES"
    return 0
  fi
  if ! plan=$(OPAMUTF8=never OPAMCOLOR=never \
                opam install --show-actions "$@" "${held_specs[@]}" 2>&1); then
    refuse_plan "$*" "$plan" "opam finds no way to install it with the held versions kept."
  fi
  touched=$(printf '%s\n' "$plan" | held_actions)
  if [ -n "$touched" ]; then
    refuse_plan "$*" "$plan" "the plan above would change a held package:
$touched"
  fi
  # A section header announces how many actions follow it.  If they are not all
  # recognised as action lines, the format is not the one read above, and a
  # change to a held package could pass unseen.
  announced=$(printf '%s\n' "$plan" |
    awk '/^=== [a-z]+ [0-9]+ packages?$/ { n += $3 } END { print n + 0 }')
  listed=$(printf '%s\n' "$plan" | awk '$1 == "-" && NF >= 4 { n++ } END { print n + 0 }')
  if [ "$announced" != "$listed" ]; then
    refuse_plan "$*" "$plan" "cannot read opam's plan ($announced actions announced, $listed read)."
  fi
  run opam install -y "$@" "${held_specs[@]}"
  check_held_unchanged
}

install_pkg() {
  local pkg="$1" want="$2" have
  have=$(installed_version "$pkg")
  if [ "$have" = "$want" ]; then
    log "$pkg $want already installed; skipping"
  else
    [ -n "$have" ] && log "$pkg $have installed, want $want; reinstalling"
    guarded_install "$pkg.$want"
  fi
}

# --- 1. released repo ------------------------------------------------------
# It goes last in rank.  It has its own definition of rocq-stdlib, and ranked
# before the default repository it makes opam plan a rebuild of the installed
# one, which the simulation above then refuses.
repo_url=$(opam repo list --all 2>/dev/null | awk -v name="$RELEASED_REPO_NAME" '$1 == name { print $2 }')
if [ -z "$repo_url" ]; then
  run opam repo add "$RELEASED_REPO_NAME" "$RELEASED_REPO_URL" --rank=-1
else
  if [ "$repo_url" = "$RELEASED_REPO_URL" ]; then
    log "$RELEASED_REPO_NAME repo already attached at $RELEASED_REPO_URL"
  else
    log "$RELEASED_REPO_NAME repo attached at $repo_url, want $RELEASED_REPO_URL; updating"
    run opam repo set-url "$RELEASED_REPO_NAME" "$RELEASED_REPO_URL"
  fi
  if [ "$(opam repo list --short 2>/dev/null | tail -1)" != "$RELEASED_REPO_NAME" ]; then
    log "$RELEASED_REPO_NAME repo is ranked before another repository; moving it last"
    run opam repo add "$RELEASED_REPO_NAME" --rank=-1
  fi
fi

# --- 2. stdpp and CoLoR ----------------------------------------------------
install_pkg rocq-stdpp "$STDPP_VERSION"
install_pkg rocq-color "$COLOR_VERSION"

# --- 3. Coq-Equations checkout ---------------------------------------------
if [ -d "$checkout/.git" ]; then
  have_commit=$(git -C "$checkout" rev-parse HEAD)
  if [ "$have_commit" = "$EQUATIONS_COMMIT" ]; then
    log "Coq-Equations checkout already at $EQUATIONS_COMMIT"
  else
    log "Coq-Equations at $have_commit, want $EQUATIONS_COMMIT"
    run git -C "$checkout" fetch --tags origin
    run git -C "$checkout" checkout "$EQUATIONS_COMMIT"
  fi
else
  run mkdir -p "$eval_dir/_external"
  run git clone "$EQUATIONS_REPO" "$checkout"
  run git -C "$checkout" checkout "$EQUATIONS_COMMIT"
fi

# --- 4. install rocq-equations from the checkout ---------------------------
if [ "$(installed_version rocq-equations)" = dev ] \
   && opam pin list 2>/dev/null | grep "rocq-equations.*$checkout" >/dev/null; then
  log "rocq-equations already pinned to the checkout and installed"
else
  # Register the pin without acting on it: `opam pin add -y` alone installs at
  # once, with nothing held.
  run opam pin add -n -y rocq-equations "git+file://$checkout#HEAD"
  guarded_install rocq-equations
fi

# --- 5. build the examples the equations-examples corpus reads --------------
# --root . keeps dune inside the checkout: it is nested under the coqhammer
# repo, which is itself a dune project, so a bare `dune build` would ascend to
# the outer root and fail with "Don't know how to build examples".
run sh -c 'cd "$1" && opam exec -- dune build --root . examples' sh "$checkout"

log "done."
log "External corpora ready. Run the grid with:  ./evaluate.sh confirmation"
