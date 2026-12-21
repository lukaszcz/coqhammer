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
# rocq-equations is pinned (as rocq-equations.dev) to the local checkout, so
# one checkout serves both the installed library and the examples corpus.
# Stdlib ships with rocq-core; it is not installed here.
#
# The switch's Rocq, dune and OCaml versions never change: every opam install
# names rocq-core, rocq-runtime, rocq-stdlib, dune and the OCaml compiler
# packages at their installed versions, and runs only after opam's plan for
# that very command shows nothing but new installs, apart from the package it
# installs or rebuilds.  Any other upgrade, downgrade, recompile or removal
# aborts the script.  rocq-released is ranked below default, whose package
# definitions it would otherwise override.
#
# The pinned versions match eval/artifacts/extraction-confirmation/provenance.env
# (commit bf435563).  The script is idempotent: it skips a package already
# installed at the pinned version and a checkout already at the pinned commit.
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
    sed -n '2,28p' "$0" | sed 's/^# \{0,1\}//'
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

# Packages held at their installed versions on every opam install.
for pkg in rocq-core dune ocaml; do
  [ -n "$(installed_version "$pkg")" ] \
    || { echo "$pkg is not installed in this switch." >&2; exit 1; }
done
# shellcheck disable=SC2046 # the package lists are meant to split
mapfile -t held < <(opam list --installed --short --columns=package \
  rocq-core rocq-runtime rocq-stdlib dune \
  $(opam list --installed --short --recursive --required-by=ocaml 'ocaml*') \
  $(opam list --installed --short --has-flag=compiler))
log "holding: ${held[*]}"

# Succeeds iff the opam plan on stdin (from --show-actions, with colour and
# UTF-8 off) only installs new packages, apart from any action on the package
# named by $1 (none if empty): every other action line reads
# "  - install ...", whereas upgrades, downgrades, recompiles and removals
# read "  - upgrade ...", "  - recompile ..." and so on.
plan_only_installs() {
  awk -v pkg="$1" '/^[[:space:]]+- / && $2 != "install" && $3 != pkg { bad = 1 }
                   END { exit bad }'
}

# Run the opam command given after $1, after checking opam's plan for exactly
# that command; it may act on the package $1 (none if empty) in any way, but
# may only install others.
checked_opam() {
  local pkg="$1" plan
  shift
  if [ "$dry_run" = false ]; then
    if ! plan=$(OPAMCOLOR=never OPAMUTF8=never "$@" --show-actions 2>&1) \
       || ! plan_only_installs "$pkg" <<<"$plan"; then
      echo "Refusing to run: $*" >&2
      echo "opam's plan changes installed packages (or failed):" >&2
      printf '%s\n' "$plan" >&2
      exit 1
    fi
  fi
  run "$@"
}

# Install version $2 of package $1 with the held packages pinned to their
# installed versions, after checking opam's plan for exactly that command: it
# may replace an installed $1 of another version, but may only install others.
held_install() {
  checked_opam "$1" opam install -y "$1.$2" "${held[@]}"
}

install_pkg() {
  local pkg="$1" want="$2" have
  have=$(installed_version "$pkg")
  if [ "$have" = "$want" ]; then
    log "$pkg $want already installed; skipping"
  else
    held_install "$pkg" "$want"
  fi
}

# --- 1. released repo, ranked below default --------------------------------
# The repo may be registered, by another switch, without being attached to
# this one: its URL comes from all registered repos, its rank from this
# switch's.
repo_url=$(opam repo list --all --color=never 2>/dev/null |
  awk -v name="$RELEASED_REPO_NAME" '$1 == name { print $2 }')
if [ -n "$repo_url" ] && [ "$repo_url" != "$RELEASED_REPO_URL" ]; then
  log "$RELEASED_REPO_NAME repo registered at $repo_url, want $RELEASED_REPO_URL; updating"
  run opam repo set-url "$RELEASED_REPO_NAME" "$RELEASED_REPO_URL"
fi
repos=$(opam repo list --this-switch --color=never 2>/dev/null)
repo_rank=$(awk -v name="$RELEASED_REPO_NAME" '$2 == name { print $1 }' <<<"$repos")
default_rank=$(awk '$2 == "default" { print $1 }' <<<"$repos")
if [ -z "$repo_rank" ]; then
  run opam repo add "$RELEASED_REPO_NAME" "$RELEASED_REPO_URL" --this-switch \
    --rank="$(( ${default_rank:-0} + 1 ))"
else
  log "$RELEASED_REPO_NAME repo already attached at $RELEASED_REPO_URL"
  if [ -n "$default_rank" ] && [ "$repo_rank" -lt "$default_rank" ]; then
    log "$RELEASED_REPO_NAME ranked $repo_rank, above default; moving it below"
    run opam repo priority "$RELEASED_REPO_NAME" "$default_rank" --this-switch
  else
    log "$RELEASED_REPO_NAME already ranked below default"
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
# Pin without installing, labelled dev (the checkout's opam file has no
# version), then install through the plan-checked path.  The stamp records the
# switch and commit of the last completed install: a dev build from another
# source or commit, or one left behind by a run interrupted after it changed
# the pin, is rebuilt from the checkout.
pin_url="git+file://$checkout#HEAD"
stamp="$eval_dir/_external/rocq-equations.installed"
want_stamp="$prefix $EQUATIONS_COMMIT"
pinned() {
  opam pin list --color=never 2>/dev/null | awk -v url="$pin_url" '
    $1 == "rocq-equations.dev" { for (i = 2; i <= NF; i++) if ($i == url) found = 1 }
    END { exit !found }'
}
if [ "$(installed_version rocq-equations)" = dev ] \
   && [ "$(cat "$stamp" 2>/dev/null)" = "$want_stamp" ] && pinned; then
  log "rocq-equations dev already installed from the checkout at $EQUATIONS_COMMIT"
else
  run rm -f "$stamp"
  pinned || run opam pin add -n -y rocq-equations.dev "$pin_url"
  if [ "$(installed_version rocq-equations)" = dev ]; then
    log "rocq-equations dev is not known to be built from the checkout; rebuilding it"
    checked_opam rocq-equations opam reinstall -y rocq-equations
  else
    held_install rocq-equations dev
  fi
  [ "$dry_run" = true ] || printf '%s\n' "$want_stamp" > "$stamp"
fi

# --- 5. build the examples the equations-examples corpus reads --------------
# --root . keeps dune inside the checkout: it is nested under the coqhammer
# repo, which is itself a dune project, so a bare `dune build` would ascend to
# the outer root and fail with "Don't know how to build examples".
run sh -c 'cd "$1" && opam exec -- dune build --root . examples' sh "$checkout"

log "done."
log "External corpora ready. Run the grid with:  ./evaluate.sh confirmation"
