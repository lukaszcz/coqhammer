#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Prints the clause estimate of the plugin (Spec_rules.clause_estimate) beside
# the clauses that E's clausifier makes of the same axioms.  No test target
# runs it: it is a record, and the estimate is not tuned to it.  Run it by
# hand from this directory, with the plugin installed and eprover on PATH:
#
#   ./calibrate-clause-estimate.sh [<directory>]
#
# It copies spec_defs.v and spec_template.v to <directory>, a temporary
# directory removed at the end when none is given, and compiles them there
# with a file it writes, which prints the estimates and dumps, with
# Hammer_dump_transl, the translations of
#
#   - the families ev, fin, vec, packet (spec_defs.v), stepv, npf
#     (spec_template.v) and list, whose generic inverses it reads, with every
#     option at its default ("default"), and the estimate of each from the
#     line "estimate:" of Hammer_spec_template;
#   - the constructor Ascii, whose typing axioms it reads, and the estimate
#     of each from Hammer_estimate_transl: by default, $_typeof_<Ascii> and
#     $_typeof_<Ascii>$applied ("default"); with Hammer AppliedTyping unset
#     and Hammer MembershipBridge set, the two joined in $_typeof_<Ascii>,
#     the guards of its eight bool arguments stated by their typing atoms
#     ("joined"); and with Hammer MembershipBridge unset again, the joined
#     axiom with those guards expanded ("expanded").
#
# For each axiom it prints a line of tab-separated fields: the axiom, the
# setting, the estimate (clauses, literals), and the clauses and literal
# occurrences that `eprover --cnf --no-preprocessing` makes of the axiom
# alone, each E run limited to 60 s.  E keeps $true and $false in the
# clauses it prints without preprocessing, and each counts as a literal
# there; an empty clause, printed as $false alone, has no literal.  No other
# prover runs.  A row whose estimate is missing or whose E run fails stops
# the script with a message naming the row.
#
# Read E's count with care: even with --no-preprocessing, E unfolds and
# removes equational definitions unless --no-eq-unfolding is given, and a
# unit clause f(X1, ..., Xn) = t, with distinct variables Xi and no f in t,
# is one.  So is an atom p(X1, ..., Xn), the equation p(X1, ..., Xn) = $true
# to E.  E prints no clause for ![X]: a(X), ![X]: X = f(X) or
# ![X]: (a(X) & b(X)), and prints a(c) and ![X]: a(f(X)).  E's count is
# below the clausal form wherever the axiom has such a unit clause; none of
# the axioms here has one.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
COQC=${COQC:-rocq c}
if [ $# -gt 0 ]; then
  dir=$1
  mkdir -p "$dir"
else
  dir=$(mktemp -d)
  trap 'rm -rf "$dir"' EXIT
fi
dir=$(cd "$dir" && pwd -P)

fail() {
  echo "calibrate-clause-estimate: $*" >&2
  exit 1
}

command -v eprover > /dev/null 2>&1 || fail "eprover is not on PATH"

# family name, as the file names it, and the qualified name of the family
families=(ev:spec_defs.ev fin:spec_defs.fin vec:spec_defs.vec
          packet:spec_defs.packet stepv:spec_template.stepv
          npf:spec_template.npf list:Corelib.Init.Datatypes.list)
ascii=Stdlib.Strings.Ascii.Ascii

cp "$here/spec_defs.v" "$here/spec_template.v" "$dir/"
{
  echo 'From Hammer Require Import Hammer.'
  echo 'From Stdlib Require Import Ascii.'
  echo 'Require Import spec_defs spec_template.'
  echo 'Goal True. idtac "calibrate: default". exact I. Qed.'
  for family in "${families[@]}"; do
    echo "Hammer_spec_template \"${family%%:*}\"."
    echo "Hammer_dump_transl \"${family%%:*}\" \"default-${family%%:*}.p\"."
  done
  echo 'Hammer_estimate_transl "Ascii".'
  echo 'Hammer_dump_transl "Ascii" "default-Ascii.p".'
  echo 'Unset Hammer AppliedTyping.'
  echo 'Set Hammer MembershipBridge.'
  echo 'Hammer_cleanup.'
  echo 'Goal True. idtac "calibrate: joined". exact I. Qed.'
  echo 'Hammer_estimate_transl "Ascii".'
  echo 'Hammer_dump_transl "Ascii" "joined-Ascii.p".'
  echo 'Unset Hammer MembershipBridge.'
  echo 'Hammer_cleanup.'
  echo 'Goal True. idtac "calibrate: expanded". exact I. Qed.'
  echo 'Hammer_estimate_transl "Ascii".'
  echo 'Hammer_dump_transl "Ascii" "expanded-Ascii.p".'
} > "$dir/calibrate.v"
for file in spec_defs spec_template calibrate; do
  (cd "$dir" && $COQC "$file.v" > "$dir/$file.out" 2>&1) || {
    cat "$dir/$file.out" >&2
    fail "$file.v does not compile"
  }
done

# The estimates printed, as lines "<setting> <axiom> <clauses> <literals>":
# that of the generic inverse of each family printed by Hammer_spec_template,
# and that of each axiom printed by Hammer_estimate_transl.
awk '
  index($0, "calibrate: ") == 1 { setting = substr($0, 12); next }
  index($0, "spec_template ") == 1 {
    axiom = "$_inversion_" substr($0, 15); next
  }
  match($0, /^estimate: clauses=[0-9]+ literals=[0-9]+$/) {
    split(substr($0, 11), counts, /[= ]/)
    print setting, axiom, counts[2], counts[4]; next
  }
  match($0, /: clauses=[0-9]+ literals=[0-9]+$/) {
    split(substr($0, RSTART + 2), counts, /[= ]/)
    print setting, substr($0, 1, RSTART - 1), counts[2], counts[4]
  }' "$dir/calibrate.out" > "$dir/estimates"

# The estimate of <axiom> under <setting>.
estimate() {
  awk -v setting="$1" -v axiom="$2" '
    $1 == setting && $2 == axiom { print $3 "\t" $4; found = 1 }
    END { if (!found) exit 1 }' "$dir/estimates" ||
    fail "no estimate of $2 ($1)"
}

# The clauses and the literal occurrences that E makes of the axiom <axiom>
# of the problem <problem>, alone, the clauses written to <stem>.cnf.
e_counts() {
  local problem=$1 axiom=$2 stem=$3
  grep -F "fof('$axiom', " "$problem" > "$stem.p" ||
    fail "$problem has no axiom $axiom"
  timeout -k 5 60 eprover --cnf --no-preprocessing "$stem.p" \
    > "$stem.cnf" 2>&1 || fail "eprover failed on $stem.p"
  grep -F 'CNFization successful' "$stem.cnf" > /dev/null ||
    fail "eprover did not clausify $stem.p"
  # Literals are separated by "|" outside quoted names; the empty clause is
  # printed as $false.
  awk '
    index($0, "cnf(") == 1 {
      clauses++
      if ($0 ~ /, \(\$false\)\)\.$/) next
      quoted = 0; literals++
      for (i = 1; i <= length($0); i++) {
        ch = substr($0, i, 1)
        if (ch == "\047") quoted = !quoted
        else if (ch == "|" && !quoted) literals++
      }
    }
    END { print clauses + 0 "\t" literals + 0 }' "$stem.cnf"
}

# One line of the table: <axiom> of <problem> under <setting>.
row() {
  local setting=$1 problem=$2 axiom=$3
  local stem=$dir/$setting-${axiom//[^A-Za-z0-9.]/_}
  local estimated counted
  estimated=$(estimate "$setting" "$axiom") ||
    fail "row $axiom ($setting): no estimate"
  counted=$(e_counts "$dir/$problem" "$axiom" "$stem") ||
    fail "row $axiom ($setting): no clause count of E"
  printf '%s\t%s\t%s\t%s\n' "$axiom" "$setting" "$estimated" "$counted"
}

printf 'axiom\tsetting\testimate clauses\testimate literals\t'
printf 'E clauses\tE literals\n'
for family in "${families[@]}"; do
  row default "default-${family%%:*}.p" "\$_inversion_${family#*:}"
done
row default default-Ascii.p "\$_typeof_$ascii"
row default default-Ascii.p "\$_typeof_$ascii\$applied"
row joined joined-Ascii.p "\$_typeof_$ascii"
row expanded expanded-Ascii.p "\$_typeof_$ascii"
