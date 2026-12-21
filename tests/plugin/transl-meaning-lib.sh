# Helpers that check the translator's output by its meaning, or by its form up
# to the numbering of fresh names.  Bash; source it.
#
# Canonical names.  The translator mints fresh names with numbers
# ($_member_57, $_case_<ind>$12, var_0_n_812, X287, ...; transl-canon.awk lists
# them all, in both the printed and the TPTP spelling).  The canonical form of
# a text renames each such number to its rank among the numbers of its family
# in order of first appearance, so $_member_57 becomes $_member_1, and a shape
# check needs no [0-9]+:
#   canon_lines [FILE...]  each line (of the files, or stdin) renamed on its
#                          own, in order: for a check on single lines
#   canon_names [FILE...]  the lines as a set: sorted by their canon_lines
#                          form, then renamed together, so that a name is the
#                          same wherever it occurs; neither the minted numbers
#                          nor the order of the lines change the result, which
#                          makes it the form for comparing two outputs
#
# Entailment.  These run ATPs (E and Vampire, whichever are installed) for
# $MEANING_TIMEOUT seconds (default 10), so a test using them runs outside the
# no-prover tests:
#   entails PROBLEM AXIOMS LABEL FORMULA [LABEL FORMULA]...
#     some prover proves every FORMULA from the AXIOMS of PROBLEM
#   not_entails PROBLEM AXIOMS LABEL FORMULA [LABEL FORMULA]...
#     some prover shows that no FORMULA follows (CounterSatisfiable) and none
#     proves one; use it only where a prover decides that quickly
# The first prover that decides (proves, or finds the conjecture
# CounterSatisfiable) settles a question; the other is stopped.  Before its
# first question to a selection, entails asks whether the selection forces a
# one-element domain, in which every equation follows: unless a prover finds
# ![X, Y]: X = Y CounterSatisfiable, as for not_entails, the check fails.  A
# regressed axiom such as ![N, M]: f(N) = M collapses the domain, as the
# selections carry no distinctness axioms.  The answer is cached per problem
# and AXIOMS.  not_entails needs no such check: a countermodel is one.
# PROBLEM is a TPTP problem the plugin dumped; its conjecture is dropped.
# AXIOMS is an extended regular expression on the axiom names, unquoted (e.g.
# '^\$_hinv_h\$'), saying which axioms a formula must follow from; empty means
# all of them.  The encoding axioms ($tdef_, $adef_, _HAMMER_COQ_TRUE and
# _HAMMER_COQ_TYPE_TYPE) are always kept: they give the TPTP symbols their
# meaning.  _HAMMER_COQ_FALSE is kept only when AXIOMS selects it, so that an
# axiom stating False does not make the selection contradictory, which the
# provers do not report as a proof: check it as p({$False}).  Restricting the
# axioms is how a check says what one axiom states, rather than what the
# problem implies.
# A FORMULA is a TPTP fof formula in which {name} stands for the TPTP symbol of
# the translator name `name`, spelled as the translator prints it with the
# suffixes Tptp_out adds: {spec_defs.ev_$a1}(X) is the application of ev to
# one argument, {Corelib.Init.Datatypes.nat_$t}(X) the membership atom of nat,
# {c} a constant or hypothesis c.  A fresh name in {...} is canonical, as
# `select_axioms PROBLEM AXIOMS | canon_names` prints it.  Each call proves its
# formulas at once, as one conjunction (a disjunction for not_entails), and
# checks them one by one only to name the ones that fail; so group the
# formulas that share a problem and axioms into one call.  On failure, both
# print "$assert_context assertion FAILED: LABEL ..." and return 1.
#
# Problems.  spec_transl.v dumps its problems into spec_transl.d/
# (hammer_dump for a goal, Hammer_dump_transl NAME FILE for the axioms of one
# declaration).  extraction_transl.v ends with Hammer_dump_transl "NAME"
# "NAME.p" for every declaration NAME it prints, into the directory the
# Makefile passes check-extraction-transl.sh as its second argument, $dump_dir:
# the axioms of NAME are "$dump_dir/NAME.p".  A declaration added there gets
# its line the same way.
# shellcheck disable=SC2016

meaning_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
# shellcheck source=tests/plugin/atp-lib.sh
. "$meaning_dir/atp-lib.sh"

# The selections entails found to have a model of two or more elements.
declare -gA meaning_spread=()

canon_awk() {
  LC_ALL=C awk -f "$meaning_dir/transl-canon.awk" "$@"
}

canon_lines() {
  canon_awk -v mode=lines "$@"
}

# The lines in the order canon_names renames them in.
canon_order() {
  canon_awk -v mode=key "$@" | LC_ALL=C sort -s -t "$(printf '\t')" -k1,1 | cut -f2-
}

canon_names() {
  canon_order "$@" | canon_awk
}

# The axioms of a TPTP problem whose names match an extended regular
# expression (all when it is empty), with the encoding axioms.
select_axioms() {
  AXIOMS=$2 LC_ALL=C awk '
    match($0, /^fof\(\047[^\047]*\047, axiom, /) {
      name = substr($0, 6, RLENGTH - 15)
      if (ENVIRON["AXIOMS"] == "" || name ~ ENVIRON["AXIOMS"] ||
          name ~ /^(\$tdef_|\$adef_|_HAMMER_COQ_(TRUE|TYPE_TYPE)$)/)
        print
    }' "$1"
}

meaning_fail() {
  echo "${assert_context:-transl} assertion FAILED: $*" >&2
  return 1
}

# Stop the provers meaning_verdict still runs, each with what it forked.
meaning_stop() {
  local pid
  for pid in "${!meaning_jobs[@]}"; do
    kill -- -"$pid" 2>/dev/null || true
  done
}

# Run the provers on a problem; print the verdict of the first that decides,
# proved, countersat or error, or else unknown.  Each prover runs in its own
# process group (set -m), which meaning_stop kills when another prover has
# decided, and on an interrupt or exit, since an interrupt no longer reaches
# it.  Call it in a subshell, as $(meaning_verdict ...): it sets traps and -m.
meaning_verdict() {
  local problem=$1 dir=$2 prover pid out verdict=unknown
  declare -gA meaning_jobs=()
  trap meaning_stop EXIT
  trap 'exit 130' INT TERM
  set -m
  [ "$have_eprover" -eq 0 ] || {
    atp_invoke E "$problem" "${MEANING_TIMEOUT:-10}" "$dir/E.out" &
    meaning_jobs[$!]=E
  }
  [ "$have_vampire" -eq 0 ] || {
    atp_invoke Vampire "$problem" "${MEANING_TIMEOUT:-10}" "$dir/Vampire.out" &
    meaning_jobs[$!]=Vampire
  }
  while [ "$verdict" = unknown ] && [ "${#meaning_jobs[@]}" -gt 0 ]; do
    wait -n -p pid "${!meaning_jobs[@]}" || true
    prover=${meaning_jobs[$pid]}
    unset "meaning_jobs[$pid]"
    out=$dir/$prover.out
    if atp_parse_error "$out"; then
      cat "$out" >&2
      verdict=error
    elif atp_proved "$prover" "$out"; then
      verdict=proved
    elif atp_countersat "$out"; then
      verdict=countersat
    fi
  done
  meaning_stop
  wait
  meaning_jobs=()
  echo "$verdict"
}

# meaning_check WANT JOIN PROBLEM AXIOMS LABEL FORMULA ...
meaning_check() {
  local want=$1 join=$2 problem=$3 axioms=$4 dir formula conjecture="" status=0 i tmpdir
  shift 4
  [ -s "$problem" ] || { meaning_fail "$1 (missing problem $problem)"; return; }
  if [ -z "${have_eprover:-}" ]; then
    tmpdir=$(mktemp -d)
    atp_detect >/dev/null
    rm -rf "$tmpdir"
    if [ "$have_eprover" -eq 0 ] && [ "$have_vampire" -eq 0 ]; then
      meaning_fail "$1 (neither E nor Vampire is installed)"
      return
    fi
  fi
  dir=$(mktemp -d)
  canon_order < <(select_axioms "$problem" "$axioms") >"$dir/axioms.p"
  if [ "$want" = proved ] && [ -z "${meaning_spread[$problem$'\t'$axioms]:-}" ]; then
    { cat "$dir/axioms.p"; echo "fof(meaning_goal, conjecture, ![X, Y]: X = Y)."; } >"$dir/goal.p"
    if [ "$(meaning_verdict "$dir/goal.p" "$dir")" != countersat ]; then
      rm -rf "$dir"
      meaning_fail "$1 (${axioms:-all axioms} of $problem may force a one-element domain:" \
        "no prover found ![X, Y]: X = Y CounterSatisfiable)"
      return
    fi
    meaning_spread[$problem$'\t'$axioms]=1
  fi
  local -a labels=() formulas=()
  while [ $# -gt 0 ]; do
    labels+=("$1")
    formula=$(printf '%s\n' "$2" | canon_awk -v mode=resolve "$dir/axioms.p" -) ||
      { rm -rf "$dir"; meaning_fail "$1 (unresolved name in $2)"; return; }
    formulas+=("$formula")
    conjecture="$conjecture${conjecture:+ $join }($formula)"
    shift 2
  done
  # One call, one problem; then each formula alone, to name the failures.
  [ "${#formulas[@]}" -gt 1 ] || conjecture=${formulas[0]}
  { cat "$dir/axioms.p"; echo "fof(meaning_goal, conjecture, $conjecture)."; } >"$dir/goal.p"
  if [ "$(meaning_verdict "$dir/goal.p" "$dir")" != "$want" ]; then
    for i in "${!formulas[@]}"; do
      { cat "$dir/axioms.p"; echo "fof(meaning_goal, conjecture, ${formulas[i]})."; } >"$dir/goal.p"
      [ "${#formulas[@]}" -eq 1 ] || [ "$(meaning_verdict "$dir/goal.p" "$dir")" != "$want" ] ||
        continue
      meaning_fail "${labels[i]} (not $want: ${formulas[i]}, from ${axioms:-all axioms} of $problem)" ||
        status=1
    done
  fi
  rm -rf "$dir"
  return "$status"
}

entails() {
  meaning_check proved '&' "$@"
}

not_entails() {
  meaning_check countersat '|' "$@"
}
