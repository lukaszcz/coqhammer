#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the output of rule_invariance.v ($1) and the problems ri-*.p it
# dumps into the directory $2, those of ri-bridge-*.p with Hammer
# MembershipBridge set and the others at its default.  The rules of a family
# I are its generic inverse $_inversion_<I> and its rules
# $_inversion_<I>$<n>; the local fact of the hypothesis h is $_hinv_h$<I>.
# Records are compared as canon-rules.py prints them, up to the numbers the
# translation mints.
#
# Usage: check-rule-invariance.sh <output> <dump directory>
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
assert_context=rule_invariance
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

out=$1
dump=$2
make_scratch_dir

# The dumps of the goal of a family <name> are ri-<name>-<dump>.p.
families="ev:spec_defs.ev fin:spec_defs.fin vec:spec_defs.vec
  packet:spec_defs.packet allp:rule_invariance.allp
  famc:rule_invariance.fam_c"
# The dumps of the rules: at 16, 128 and 1024 predictions, with the
# unrelated lemma, and minimized to one rule.
rule_dumps="16 128 1024 extra rule"
# The dumps of the fact: those and the one minimized to the fact.
fact_dumps="$rule_dumps fact"

# The rules of the family <family> in the problem <file>.
family_rules() {
  canon_rules "$1" "\$_inversion_$2" |
    selected_lines -E "^\\\$_inversion_$(literal_pattern "$2")(\\\$[0-9]+)?: "
}

# The local facts of the hypotheses <h> in the problem <file>, of all of
# them without <h>.
facts_of() {
  canon_rules "$1" "\$_hinv_${2:+$2\$}"
}

# The rules at patterns among the rules on the input.
at_patterns() {
  selected_lines -E '^[^ ]*\$[0-9]+: '
}

# The generic inverses among the rules on the input.
generic() {
  selected_lines -Ev '^[^ ]*\$[0-9]+: '
}

# The output of <command>... is the text of the reference <reference>,
# named <label>, which states something.
require_same() {
  local reference=$1 label=$2
  shift 2
  [ -s "$scratch/$reference" ] || fail "$label (the reference is empty)"
  "$@" > "$scratch/found" || fail "$label (the records cannot be read)"
  diff -u "$scratch/$reference" "$scratch/found" >&2 ||
    fail "$label (differs from the reference)"
}

# Invariance of the rules and of the local fact of h.
for entry in $families; do
  name=${entry%%:*}
  family=${entry#*:}
  family_rules "$dump/ri-$name-16.p" "$family" > "$scratch/rules-$name"
  for d in $rule_dumps; do
    file=$dump/ri-$name-$d.p
    require_same "rules-$name" "$name rules at $d" \
      family_rules "$file" "$family"
    require_records "$file" "\$_inversion_$family" 1
  done
  facts_of "$dump/ri-$name-16.p" h > "$scratch/fact-$name"
  [ "$(wc -l < "$scratch/fact-$name")" -eq 1 ] ||
    fail "$name (expected one local fact of h at 16)"
  for d in $fact_dumps; do
    require_same "fact-$name" "$name fact at $d" \
      facts_of "$dump/ri-$name-$d.p" h
  done
  require_records "$dump/ri-$name-fact.p" "\$_inversion_$family" 0
  require_records "$dump/ri-$name-128.p" rule_invariance.extra_premise 0
  require_records "$dump/ri-$name-extra.p" rule_invariance.extra_premise 1
  if [ "$name" != packet ]; then
    [ -n "$(at_patterns < "$scratch/rules-$name")" ] ||
      fail "$name (no rule at a pattern)"
  fi
done

# The rules of ev are the same without the bundle of its index type nat.
nat_inverse='$_inversion_Corelib.Init.Datatypes.nat'
require_records "$dump/ri-ev-rule.p" "$nat_inverse" 0
require_records "$dump/ri-ev-1024.p" "$nat_inverse" 1

# One typing axiom of each inhabitant of fin and one applied typing of each
# of a product type, one local fact of each of the others, and one generic
# inverse.
fin_inverse='$_inversion_spec_defs.fin'
for count in 2 16; do
  file=$dump/ri-inhabitants-$count.p
  require_records "$file" "$fin_inverse" 1
  for i in $(seq 1 $((count / 2))); do
    require_records "$file" "\$_typeof_x$i" 1
    require_records "$file" "\$_typeof_x$i\$applied" 0
    require_records "$file" "\$_hinv_x$i\$spec_defs.fin" 1
    require_records "$file" "\$_typeof_g$i" 1
    require_records "$file" "\$_typeof_g$i\$applied" 1
    require_records "$file" "\$_hinv_g$i\$spec_defs.fin" 0
  done
  [ "$(grep -c "^fof('\\\$_typeof_[xg][0-9]*'" "$file")" -eq "$count" ] ||
    fail "inhabitants-$count (not one typing axiom an inhabitant)"
done

# The rules add nothing else to a bundle: its records but the rules have
# the same names, up to fresh numbers, with the rules and without them.
for entry in $families; do
  name=${entry%%:*}
  family=${entry#*:}
  [ "$name" != packet ] || continue
  on=$dump/ri-bundle-$name-on.p
  off=$dump/ri-bundle-$name-off.p
  diff -u <(record_names "$off") <(record_names "$on") >&2 ||
    fail "bundle of $name (states more than the rules)"
  require_same "rules-$name" "bundle of $name" family_rules "$on" "$family"
  family_rules "$off" "$family" > "$scratch/off"
  [ -z "$(at_patterns < "$scratch/off")" ] ||
    fail "bundle of $name (rules at patterns with the switches unset)"
done

# ev and vec translated in either order, cold and warm, and again, and the
# goals over both in either order, whose fact of ev is the one of ev alone.
for entry in ev:spec_defs.ev vec:spec_defs.vec; do
  name=${entry%%:*}
  family=${entry#*:}
  for d in first second again; do
    require_same "rules-$name" "$name translated $d" \
      family_rules "$dump/ri-order-$name-$d.p" "$family"
  done
  for d in ev-vec vec-ev; do
    require_same "rules-$name" "$name in the goal $d" \
      family_rules "$dump/ri-order-$d.p" "$family"
  done
done
facts_of "$dump/ri-order-ev-vec.p" > "$scratch/order-facts"
[ "$(wc -l < "$scratch/order-facts")" -eq 2 ] ||
  fail "goal ev-vec (expected the local facts of h and v)"
require_same order-facts "goal vec-ev" facts_of "$dump/ri-order-vec-ev.p"
require_same fact-ev "the fact of h in the goal ev-vec" \
  facts_of "$dump/ri-order-ev-vec.p" h

# Cutoffs.  The cover of ev is cut by the work after a partial branch, that
# of fin at its root.
cp "$out" "$scratch/output"

# Where the work cuts the first cover of <family> in the output: "root" at
# its root, "partial" at another leaf after a leaf decided (stop=no),
# "first" at another leaf before any is decided, "none" nowhere.
cover_cut() {
  cover_of output "$1" | awk '
    index($0, "leaf ") == 1 && !cut {
      if (!index($0, " stop=work "))
        decided = decided || index($0, " stop=no ")
      else if (index($0, "] root stop="))
        cut = "root"
      else
        cut = decided ? "partial" : "first"
    }
    END { print cut ? cut : "none" }'
}
for entry in spec_defs.ev:partial spec_defs.fin:root; do
  cut=$(cover_cut "${entry%%:*}")
  [ "$cut" = "${entry#*:}" ] ||
    fail "cover of ${entry%%:*} (cut: $cut; expected: ${entry#*:})"
done

# Each dump of a cutoff, ri-<dump>.p, holds one generic inverse of the
# family cut, the one of the reference rules-<reference>.  A cover cut
# short states no rule at a pattern, and a local fact cut short leaves the
# rules of its family as they are.  The entries are
# <dump>:<family>:<reference>:<what is cut>.
family_rules "$dump/ri-cut-evl-full.p" chain_defs.evl > "$scratch/rules-evl"
for entry in cut-ev-cover:spec_defs.ev:ev:cover \
             cut-fin-cover:spec_defs.fin:fin:cover \
             cut-ev-fact:spec_defs.ev:ev:fact \
             cut-ev-layers:spec_defs.ev:ev:fact \
             cut-evl-fact:chain_defs.evl:evl:fact \
             cut-evl-layers:chain_defs.evl:evl:fact; do
  IFS=: read -r name family reference cut <<< "$entry"
  file=$dump/ri-$name.p
  require_records "$file" "\$_inversion_$family" 1
  if [ "$cut" = fact ]; then
    require_same "rules-$reference" "$name" family_rules "$file" "$family"
  else
    family_rules "$file" "$family" > "$scratch/cut"
    generic < "$scratch/rules-$reference" > "$scratch/generic-$reference"
    require_same "generic-$reference" "$name" generic < "$scratch/cut"
    [ -z "$(at_patterns < "$scratch/cut")" ] ||
      fail "$name (a rule of the cover cut short)"
  fi
done

# A local fact cut after its first layer is the fact of one layer, which
# the full one is not.
facts_of "$dump/ri-cut-ev-layers.p" h > "$scratch/fact-ev-layer"
require_same fact-ev-layer "ev cut by the work" \
  facts_of "$dump/ri-cut-ev-fact.p" h
! cmp -s "$scratch/fact-ev-layer" "$scratch/fact-ev" ||
  fail "ev cut by the work (the fact is not cut)"
facts_of "$dump/ri-cut-evl-layers.p" h > "$scratch/fact-evl-layer"
require_same fact-evl-layer "evl cut by the work" \
  facts_of "$dump/ri-cut-evl-fact.p" h
facts_of "$dump/ri-cut-evl-full.p" h > "$scratch/fact-evl"
! cmp -s "$scratch/fact-evl-layer" "$scratch/fact-evl" ||
  fail "evl cut by the work (the fact is not cut)"

# The goal over vec bool with Hammer MembershipBridge set states the rules
# and the fact of h of the goal at the default.
for d in 16 128 1024; do
  file=$dump/ri-bridge-vec-$d.p
  require_same rules-vec "vec rules with the bridge at $d" \
    family_rules "$file" spec_defs.vec
  require_same fact-vec "vec fact with the bridge at $d" facts_of "$file" h
done

# The problems of the goals over vec bool, which mention bool as a term,
# carry one bridge of bool with Hammer MembershipBridge set, and none at
# the default: it anchors the bridges --resolve requires of every dump of
# the goal with the bridge whose rules or facts mention a bridged type as a
# term.
bool_typing='![V1]:(t(V1,cCorelib_2eInit_2eDatatypes_2ebool) <=> '
for file in "$dump"/ri-bridge-vec-*.p "$dump"/ri-vec-*.p \
            "$dump"/ri-order-ev-vec.p "$dump"/ri-order-vec-ev.p; do
  case $(basename "$file") in
    ri-bridge-*) count=1 ;;
    *) count=0 ;;
  esac
  canon_rules "$file" '$_member_' > "$scratch/members"
  found=$(selected_lines -cF ": $bool_typing" "$scratch/members")
  [ "$found" -eq "$count" ] ||
    fail "$(basename "$file") (expected $count bridges of bool; found $found)"
done

# The fact of h in allp, that of every dump of its goal, mentions the lift
# of its lambda with the defining axiom appended: it anchors the defining
# axioms --resolve requires and their comparison with the records.
grep -qF ' ;; *: ' "$scratch/fact-allp" ||
  fail "allp (the fact of h carries no defining axiom of a lift)"

# The dumps <file>..., described as <label>, resolve their rules and facts.
resolve_dumps() {
  local label=$1
  shift
  canon_rules --resolve '$_inversion_' '$_hinv_' -- "$@" >&2 ||
    fail "resolution (a dump $label lacks what a rule or a fact mentions)"
}

# Every dump resolves its rules and facts, names no record twice, and E's
# clausifier accepts it.  The dumps with the bridge are resolved apart from
# those at the default, which state no bridge.  Definitions are introduced
# at a fudge factor of 4: the default leaves the induction principle of
# Hexadecimal.uint, selected at 1024 predictions, exponential to clausify.
default_dumps=()
for file in "$dump"/ri-*.p; do
  case $(basename "$file") in
    ri-bridge-*) ;;
    *) default_dumps+=("$file") ;;
  esac
done
resolve_dumps "at the default" "${default_dumps[@]}"
resolve_dumps "with the bridge" "$dump"/ri-bridge-*.p
for file in "$dump"/ri-*.p; do
  timeout -k 5 60 eprover --cnf --no-preprocessing --definitional-cnf=4 \
    "$file" > /dev/null 2> "$scratch/e.err" ||
    fail "$(basename "$file") (E does not accept it: $(head -c 300 \
      "$scratch/e.err"))"
done

require_spec_limits_restored "$out"
