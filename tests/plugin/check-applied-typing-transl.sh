#!/usr/bin/env bash
# Checks the output of applied_typing_transl.v ($1) and the problems it dumps
# into the directory $2.  The output is split at the lines
# "applied_typing: <part> <declaration>" the file prints.
set -euo pipefail

all=$1
dumps=$2
assert_context=applied_typing_transl
bundle_marker='applied_typing: '
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

m=applied_typing_transl
dt=Corelib.Init.Datatypes
nat=$dt.nat
typeof='$_typeof_'
declarations=(S vcons vec list Nat.add ev P dmk twice is_zero lit)

# Formulas as Hammer_transl prints them.
hastype() { printf '(($HasType @ %s) @ %s)' "$1" "$2"; }
app() {
  local term=$1 arg
  shift
  for arg in "$@"; do
    term="($term @ $arg)"
  done
  printf '%s' "$term"
}
arrow() { app '$_arrow' "$1" "$2"; }
implies() { printf '((=> @ %s) @ %s)' "$1" "$2"; }
guarded() { printf '![%s : $Any]: (%s)' "$1" "$(implies "$2" "$3")"; }
conj() { printf '((& @ %s) @ %s)' "$1" "$2"; }

# The bundle in $out has one axiom <name>, which is <formula> up to fresh
# identifiers.
require_axiom() {
  local name=$1
  local expected="$1: $2"
  local found
  read_unique_line "$name in $current" "$name: "
  found=$(printf '%s\n' "$unique_line" | canonical_ids line)
  [ "$found" = "$expected" ] ||
    fail "$name in $current ($unique_line; expected up to fresh identifiers: $expected)"
}

# The typing axiom of <constant> is <membership> and its applied typing axiom
# <applied> by default and on again; with the switch off, the typing axiom is
# <off> and there is no applied typing axiom.
require_typing_pair() {
  local decl=$1 constant=$2 membership=$3 applied=$4 off=$5 part
  for part in default on; do
    bundle "$part" "$decl"
    require_axiom "$typeof$constant" "$membership"
    require_axiom "$typeof$constant\$applied" "$applied"
  done
  bundle off "$decl"
  require_axiom "$typeof$constant" "$off"
  forbid_line "applied typing of $constant in $current" "$typeof$constant\$applied: "
}

# A constant without erasable content: the applied typing axiom is added by
# the switch, and the typing axiom is <membership> either way.
require_pair_or_membership() {
  require_typing_pair "$1" "$2" "$3" "$4" "$3"
}

# A constant with erasable content: with the switch off, the two axioms are
# conjoined under the name of the typing axiom.
require_pair_or_conjunction() {
  require_typing_pair "$1" "$2" "$3" "$4" "$(conj "$3" "$4")"
}

# Prints the lines of the axiom set <on> (format transl or tptp) with each
# applied typing axiom $_typeof_<c>$applied removed, or, where the typing
# axiom of <c> in the axiom set <off> is the conjunction of the two formulas
# of <on>, joined in place into $_typeof_<c>.  Formulas are compared up to
# digits.  A constant with erasable content whose typing axiom in <off> lost
# its applied conjunct, and is its membership alone, compares equal, since its
# applied typing axiom is then dropped; require_pair_or_conjunction pins the
# conjunction for is_zero and lit.
join_or_drop_applied() {
  awk -v format="$1" -v off="$3" '
    function name_of(line) {
      if (format == "tptp")
        return substr(line, 6, index(substr(line, 6), "\047") - 1)
      return substr(line, 1, index(line, ": ") - 1)
    }
    function formula_of(line,   rest) {
      if (format == "tptp") {
        rest = substr(line, index(line, ", axiom, ") + 9)
        return substr(rest, 1, length(rest) - 2)
      }
      return substr(line, index(line, ": ") + 2)
    }
    function typing_line(name, formula) {
      if (format == "tptp")
        return "fof(\047" name "\047, axiom, " formula ")."
      return name ": " formula
    }
    function joined(membership, applied) {
      if (format == "tptp")
        return "(" membership " & " applied ")"
      return "((& @ " membership ") @ " applied ")"
    }
    function skeleton(text) { gsub(/[0-9]+/, "", text); return text }
    function is_typing(name) { return index(name, "$_typeof_") == 1 }
    FILENAME == off {
      if (is_typing(name_of($0))) off_typing[name_of($0)] = skeleton(formula_of($0))
      next
    }
    {
      name = name_of($0)
      if (is_typing(name) && name ~ /\$applied$/) {
        applied[substr(name, 1, length(name) - 8)] = formula_of($0)
        next
      }
      line[++n] = $0
    }
    END {
      for (i = 1; i <= n; i++) {
        name = name_of(line[i])
        if (is_typing(name) && name in applied) {
          both = joined(formula_of(line[i]), applied[name])
          if (skeleton(both) == off_typing[name]) {
            print typing_line(name, both)
            continue
          }
        }
        print line[i]
      }
    }' "$3" "$2"
}

# The names of the typing axioms of the axiom set <file> that are listed more
# than once.
repeated_typings() {
  awk -v format="$1" '
    format == "tptp" { name = substr($0, 6, index(substr($0, 6), "\047") - 1) }
    format != "tptp" { name = substr($0, 1, index($0, ": ") - 1) }
    index(name, "$_typeof_") == 1 { print name }' "$2" | sort | uniq -d
}

# Fails unless the axiom set <off>, with the switch off, is the axiom set
# <on> with each applied typing axiom removed or joined into its typing axiom
# as its second conjunct, with no other difference.  Each set has no axiom
# twice, and <off> has no applied typing axiom.  Bundles are compared up to
# fresh identifiers, in the order of their text without digits; problems,
# whose fresh identifiers are numbered apart and order the lines, up to
# digits.
require_applied_split() {
  local label=$1 format=$2 on=$3 off=$4 file
  local -a repeated
  for file in "$on" "$off"; do
    mapfile -t repeated < <(repeated_typings "$format" "$file")
    [ "${#repeated[@]}" -eq 0 ] ||
      fail "$label (more than one axiom of: ${repeated[*]} in $file)"
  done
  ! grep -q '\$_typeof_[^ ]*\$applied' "$off" ||
    fail "$label (an applied typing axiom with the switch off)"
  join_or_drop_applied "$format" "$on" "$off" > "$scratch/joined"
  if [ "$format" = tptp ]; then
    [ "$(sed 's/[0-9]//g' "$scratch/joined" | sort)" = "$(sed 's/[0-9]//g' "$off" | sort)" ] ||
      fail "$label (differs from the problem with the switch on beyond the applied typing axioms)"
  else
    [ "$(lines_by_skeleton "$scratch/joined")" = "$(lines_by_skeleton "$off")" ] ||
      fail "$label (differs from the bundle with the switch on beyond the applied typing axioms)"
  fi
}

# The lines of <file> up to fresh identifiers.  A bundle is printed in the
# order of the names of its axioms, which hold fresh identifiers, so the
# lines are first put in the order of their text without digits.
lines_by_skeleton() {
  awk '{ key = $0; gsub(/[0-9]+/, "", key); print key "\t" $0 }' "$1" |
    sort -s -t "$(printf '\t')" -k1,1 | cut -f2- | canonical_ids file
}

# The pair of S, of the dependent constructor vcons, of the type formers vec
# and list, and of Nat.add.
S=$dt.S
v='var_0_$Anonymous_#1'
require_pair_or_membership S "$S" "$(hastype "$S" "$(arrow "$nat" "$nat")")" \
  "$(guarded "$v" "$(hastype "$v" "$nat")" "$(hastype "$(app "$S" "$v")" "$nat")")"

vcons=$m.vcons
vec=$m.vec
a='var_0_A_#1' n='var_1_n_#2' x='var_2_$Anonymous_#3' u='var_3_$Anonymous_#4'
require_pair_or_membership vcons "$vcons" "$(hastype "$vcons" '$_type_#1')" \
  "$(guarded "$a" "$(hastype "$a" Type)" \
       "$(guarded "$n" "$(hastype "$n" "$nat")" \
            "$(guarded "$x" "$(hastype "$x" "$a")" \
                 "$(guarded "$u" "$(hastype "$u" "$(app "$vec" "$a" "$n")")" \
                      "$(hastype "$(app "$vcons" "$a" "$n" "$x" "$u")" \
                           "$(app "$vec" "$a" "$(app "$S" "$n")")")")")")")"

a='var_0_A_#1' n='var_1_$Anonymous_#2'
require_pair_or_membership vec "$vec" "$(hastype "$vec" "$(arrow Type "$(arrow "$nat" Type)")")" \
  "$(guarded "$a" "$(hastype "$a" Type)" \
       "$(guarded "$n" "$(hastype "$n" "$nat")" "$(hastype "$(app "$vec" "$a" "$n")" Type)")")"

list=$dt.list
a='var_0_A_#1'
require_pair_or_membership list "$list" "$(hastype "$list" "$(arrow Type Type)")" \
  "$(guarded "$a" "$(hastype "$a" Type)" "$(hastype "$(app "$list" "$a")" Type)")"

add=Corelib.Init.Nat.add
n='var_0_n_#1' p='var_1_m_#2'
require_pair_or_membership Nat.add "$add" \
  "$(hastype "$add" "$(arrow "$nat" "$(arrow "$nat" "$nat")")")" \
  "$(guarded "$n" "$(hastype "$n" "$nat")" \
       "$(guarded "$p" "$(hastype "$p" "$nat")" "$(hastype "$(app "$add" "$n" "$p")" "$nat")")")"

# The constructor dmk keeps its proof field as a premise between the guards of
# its data fields, and its application omits the proof.
dmk=$m.dmk
n='var_0_n_#1' x='var_2_$Anonymous_#2' y='var_3_$Anonymous_#3'
require_pair_or_membership dmk "$dmk" "$(hastype "$dmk" '$_type_#1')" \
  "$(guarded "$n" "$(hastype "$n" "$nat")" \
       "$(implies "(~ @ $(app "$m.P" "$n"))" \
            "$(guarded "$x" "$(hastype "$x" "$nat")" \
                 "$(guarded "$y" "$(hastype "$y" "$nat")" \
                      "$(hastype "$(app "$dmk" "$n" "$x" "$y")" "$(app "$m.dpack" "$n")")")")")")"

# The plain definition twice.
twice=$m.twice
f='var_0_f_#1' n='var_1_n_#2'
require_pair_or_membership twice "$twice" \
  "$(hastype "$twice" "$(arrow "$(arrow "$nat" "$nat")" "$(arrow "$nat" "$nat")")")" \
  "$(guarded "$f" "$(hastype "$f" "$(arrow "$nat" "$nat")")" \
       "$(guarded "$n" "$(hastype "$n" "$nat")" "$(hastype "$(app "$twice" "$f" "$n")" "$nat")")")"

# No applied typing for a constant without erasable content whose target is
# a proposition: the predicate ev has no typing axiom, and the parameter P
# has its membership alone.
for part in default off on; do
  bundle "$part" ev
  forbid_line "typing of ev in $current" "$typeof$m.ev"
  bundle "$part" P
  require_axiom "$typeof$m.P" "$(hastype "$m.P" "$(arrow "$nat" Prop)")"
  forbid_line "applied typing of P in $current" "$typeof$m.P\$applied: "
done

# A type with erasable content: the membership and the applied form are two
# axioms with the switch on and their conjunction with it off, for the
# function is_zero into an enumeration and for the predicate lit on one.
n='var_0_n_#1'
is_zero=$m.is_zero
is_zero_at() { printf '((%s @ %s) = %s.%s)' "$is_zero" "$n" "$dt" "$1"; }
require_pair_or_conjunction is_zero "$is_zero" \
  "$(hastype "$is_zero" "$(arrow "$nat" "$dt.bool")")" \
  "$(guarded "$n" "$(hastype "$n" "$nat")" \
       "((| @ $(conj "$(is_zero_at true)" '$True')) @ $(conj "$(is_zero_at false)" '$True'))")"
l='var_0_l_#1'
lit=$m.lit
require_pair_or_conjunction lit "$lit" "$(hastype "$lit" "$(arrow "$m.light" Prop)")" \
  "$(guarded "$l" "((| @ $(conj "($l = $m.red)" '$True')) @ $(conj "($l = $m.green)" '$True'))" \
       "$(hastype "$(app "$lit" "$l")" Prop)")"

# An application of the constructor exist of the subset type sig is erased
# to its carrier, so the applied form of exist concludes the guard of the
# carrier and the predicate, two of its own premises: a tautology, which is
# not emitted, whereas
# the constructors S and dmk and the functions Nat.add and is_zero keep
# theirs.  With the switch off, the typing axiom is the conjunction of the
# membership and that applied form, as for any type with erasable content.
exist=Corelib.Init.Specif.exist
exist_applied() {
  local a="var_0_A_#$1" p="var_1_P_#$2" x="var_2_x_#$3"
  guarded "$a" "$(hastype "$a" Type)" \
    "$(guarded "$p" "$(hastype "$p" "$(arrow "$a" Prop)")" \
         "$(guarded "$x" "$(hastype "$x" "$a")" \
              "$(implies "($p @ $x)" "$(conj "$(hastype "$x" "$a")" "($p @ $x)")")")")"
}
for part in default on; do
  bundle "$part" exist
  require_axiom "$typeof$exist" "$(hastype "$exist" '$_type_#1')"
  forbid_line "applied typing of exist in $current" "$typeof$exist\$applied: "
done
bundle off exist
require_axiom "$typeof$exist" "$(conj "$(hastype "$exist" '$_type_#1')" "$(exist_applied 2 3 4)")"

# With the switch on again every bundle is the default one, and with it off
# the default one with its applied typing axioms removed, or joined into the
# typing axiom for a type with erasable content.
for decl in "${declarations[@]}"; do
  bundle default "$decl"
  cp "$out" "$scratch/default"
  bundle on "$decl"
  [ "$(canonical_ids file < "$out")" = "$(canonical_ids file < "$scratch/default")" ] ||
    fail "$decl on (differs from the default bundle)"
  bundle off "$decl"
  cp "$out" "$scratch/off"
  require_applied_split "$decl off" transl "$scratch/default" "$scratch/off"
done

# Under ClosureGuards S and vcons keep their applied typing axioms, and with
# the switch off they have the membership alone.
v='var_0_$Anonymous_#1'
bundle closure S
require_axiom "$typeof$S" "$(hastype "$S" "$(arrow "$nat" "$nat")")"
require_axiom "$typeof$S\$applied" \
  "$(guarded "$v" "$(hastype "$v" "$nat")" "$(hastype "$(app "$S" "$v")" "$nat")")"
bundle closure vcons
read_unique_line "applied typing of vcons in $current" "$typeof$vcons\$applied: "
for decl in S vcons; do
  bundle closure "$decl"
  cp "$out" "$scratch/closure"
  bundle closure-off "$decl"
  cp "$out" "$scratch/closure-off"
  require_applied_split "$decl closure-off" transl "$scratch/closure" "$scratch/closure-off"
done
bundle closure-off S
require_axiom "$typeof$S" "$(hastype "$S" "$(arrow "$nat" "$nat")")"
bundle closure-off vcons
require_axiom "$typeof$vcons" "$(hastype "$vcons" '$_type_#1')"

# The dumped typing axioms of S and of the hypothesis f : nat -> nat, up to
# fresh identifiers: the membership and the applied form by default, on
# again and under ClosureGuards, the membership alone with the switch off.
tptp_nat=cCorelib_2eInit_2eDatatypes_2enat
tptp_var='Vvar__0___24Anonymous__#1'
require_dumped_axiom() {
  local problem=$1 name=$2 expected
  expected=$(printf "fof('%s', axiom, %s)." "$2" "$3")
  out=$dumps/$problem
  read_unique_line "$name in $problem" "fof('$name', axiom, "
  [ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$expected" ] ||
    fail "$name in $problem ($unique_line; expected up to fresh identifiers: $expected)"
}
require_dumped_typing() {
  local problem=$1 name=$2 symbol=$3 applied=$4
  require_dumped_axiom "$problem" "$name" "c_24__arrow___24t($tptp_nat,$tptp_nat,$symbol)"
  if [ "$applied" = yes ]; then
    require_dumped_axiom "$problem" "$name\$applied" \
      "![$tptp_var]:(${tptp_nat}___24t($tptp_var) => ${tptp_nat}___24t(${symbol}___24a1($tptp_var)))"
  else
    forbid_line "applied typing $name in $problem" "fof('$name\$applied', "
  fi
}
for problem in applied-on1.p applied-closure-on.p; do
  require_dumped_typing "$problem" "${typeof}f" cf yes
  require_dumped_typing "$problem" "$typeof$S" cCorelib_2eInit_2eDatatypes_2eS yes
done
for problem in applied-off.p applied-closure-off.p; do
  require_dumped_typing "$problem" "${typeof}f" cf no
  require_dumped_typing "$problem" "$typeof$S" cCorelib_2eInit_2eDatatypes_2eS no
done

# On, off and on again: the two problems with the switch on are the same,
# and the problem with the switch off is the one with it on with its applied
# typing axioms removed, or joined into the typing axiom for a type with
# erasable content, by default and under ClosureGuards.
cmp -s "$dumps/applied-on1.p" "$dumps/applied-on2.p" ||
  fail "applied-on2.p (differs from applied-on1.p)"
require_applied_split applied-off.p tptp "$dumps/applied-on1.p" "$dumps/applied-off.p"
require_applied_split applied-closure-off.p tptp "$dumps/applied-closure-on.p" \
  "$dumps/applied-closure-off.p"

echo "applied typing translation assertions passed"
