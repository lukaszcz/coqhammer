# shellcheck shell=bash
# Shared assertion helpers for the translation-shape check scripts.
#
# Hammer generates fresh identifiers for lifted symbols and their binders, so
# assertions must parse those identifiers out of the emitted line and correlate
# them, rather than baking a particular numbering into a regular expression.
#
# Sourcing scripts must set:
#   out             - path to the captured translator output (or let
#                     select_section set it)
#   assert_context  - short name of the suite, used in failure messages
#
# and, to use bundle:
#   all             - path to the captured translator output
#   bundle_marker   - the text the output prints before "<part> <declaration>"
#                     on the line that begins each bundle
#
# Dollar signs in generated identifiers are literal.  parse_binders assigns its
# named arrays indirectly through mapfile's array-name argument, so these
# helpers need nothing newer than Bash 4.0.
# shellcheck disable=SC2016,SC2154

fail() {
  echo "$assert_context assertion FAILED: $*" >&2
  exit 1
}

# <text> with the characters . [ \ * ^ $ escaped, which a basic, an
# extended and a Perl regular expression all read as operators, so that a
# name of letters, digits, "_", "'", "~" and "." put into any of them
# matches itself alone.
literal_pattern() {
  printf '%s\n' "$1" | sed 's/[.[\*^$]/\\&/g'
}

# Every output line beginning with the given literal prefix.
lines_with_prefix() {
  awk -v prefix="$1" 'index($0, prefix) == 1' "$out"
}

# Fails unless the limits of the speculative translation are at their
# defaults at the end of the output <all>.  Hammer_spec_limits prints every
# limit on a line "spec limits: ..." at each change, and Hammer_cleanup
# resets none of them, so the last such line is what the file leaves set.
require_spec_limits_restored() {
  local defaults last
  defaults="spec limits: depth=2 family_size_factor=4 family_clause_factor=4"
  defaults="$defaults cover_work=16384 charge_skipped=1 hyp_survivors=2"
  defaults="$defaults hyp_layers=8 hyp_work=4096 hyp_size=4096"
  defaults="$defaults hyp_clause_factor=4"
  defaults="$defaults hyp_clause_cap=256"
  last=$(awk 'index($0, "spec limits: ") == 1' "$1" | tail -n 1)
  [ "$last" = "$defaults" ] ||
    fail "limits (the defaults are not restored: ${last:-no limits printed})"
}

# canon-rules.py of this directory on the arguments given: the records of
# a dumped problem up to the numbers the translation mints, or with
# --resolve what dumped problems lack to resolve them.  Python writes no
# compiled module into the source tree.  Of the three canonical forms here,
# this is the one for dumped problems whose records are compared whole,
# with the definitions of the lifted symbols they mention and with the
# writer's two spellings of an applied constant and of a typing atom made
# one; canonical_ids is the one for the output of Hammer_transl, and
# inversion_records the one, free of Python, for the checks of the
# translation that run without a prover (NO_PROVER_VOS of the Makefile),
# which may not call Python.
canon_rules() {
  PYTHONDONTWRITEBYTECODE=1 \
    python3 "$(dirname "${BASH_SOURCE[0]}")/canon-rules.py" "$@"
}

# Sets scratch to a new temporary directory, removed when the script exits,
# for the files the helpers below write.
make_scratch_dir() {
  scratch=$(mktemp -d)
  trap 'rm -rf "$scratch"' EXIT
}

# Point $out at the part of the captured output <all> that belongs to <name>,
# written to $scratch/section (see make_scratch_dir): the lines after the line
# "<marker><name>", which must occur exactly once, up to the next line
# beginning with <marker>.
select_section() {
  local all=$1
  local marker=$2
  local name=$3
  local markers
  markers=$(grep -Fxc -- "$marker$name" "$all" || true)
  [ "$markers" -eq 1 ] || fail "$name (expected one begin marker; found $markers)"
  awk -v start="$marker$name" -v marker="$marker" '
    $0 == start { inside = 1; next }
    index($0, marker) == 1 { inside = 0 }
    inside' "$all" > "$scratch/section"
  out=$scratch/section
}

# Point $out at the bundle of <declaration> in <part> of the output $all: the
# section after the line "$bundle_marker<part> <declaration>" (see
# select_section).  Sets current to "<part>:<declaration>", which failure
# messages name.
bundle() {
  current=$1:$2
  select_section "$all" "$bundle_marker" "$1 $2"
}

# Sets unique_line to the single output line beginning with the given
# literal prefix.  It runs in the calling shell, not in a command
# substitution, so that a missing or repeated line ends the script even where
# errexit does not apply, as in the condition of an if.
read_unique_line() {
  local label=$1
  local prefix=$2
  local lines
  mapfile -t lines < <(lines_with_prefix "$prefix")
  if [ "${#lines[@]}" -ne 1 ]; then
    fail "$label (expected one line beginning with: $prefix; found ${#lines[@]})"
  fi
  unique_line=${lines[0]}
}

# The single output line beginning with the given literal prefix.
get_unique_line() {
  read_unique_line "$1" "$2"
  printf '%s\n' "$unique_line"
}

# The single output line beginning with <prefix> is <expected>.
require_exact_line() {
  local label=$1
  local prefix=$2
  local expected=$3
  read_unique_line "$label" "$prefix"
  [ "$unique_line" = "$expected" ] || fail "$label ($unique_line; expected: $expected)"
}

# The single output line beginning with <prefix> matches the extended regular
# expression <regex>.
require_line_matching() {
  local label=$1
  local prefix=$2
  local regex=$3
  read_unique_line "$label" "$prefix"
  printf '%s\n' "$unique_line" | grep -Eq -- "$regex" ||
    fail "$label ($unique_line; expected to match: $regex)"
}

# Reads the first universal binder list of the TPTP line <line>: the text up
# to and including "![<variables>]:(" into tptp_prefix, and its variables, in
# order, into the array tptp_binders.
read_tptp_binders() {
  local label=$1
  local line=$2
  tptp_prefix=$(printf '%s\n' "$line" | grep -Eo '^[^[]*!\[[^]]*\]:\(') ||
    fail "$label (no universal binder list in: $line)"
  IFS=, read -r -a tptp_binders <<< "$(printf '%s\n' "$tptp_prefix" | sed -E 's/^[^[]*!\[([^]]*)\]:\($/\1/')"
}

# The TPTP line <guarded> is the line <unguarded> with the formulas <guard>...
# as antecedents, in order, of the formula under its first universal binder
# list: each guard g is inserted as "g => (" after the binder list, and closed
# by a parenthesis before the final period.
require_guards_inserted() {
  local label=$1
  local unguarded=$2
  local guarded=$3
  shift 3
  local guard antecedents= closing= expected
  read_tptp_binders "$label" "$unguarded"
  for guard in "$@"; do
    antecedents+="$guard => ("
    closing+=")"
  done
  expected=${unguarded/#"$tptp_prefix"/"$tptp_prefix$antecedents"}
  expected="${expected%.}$closing."
  [ "$guarded" = "$expected" ] ||
    fail "$label (expected:
$expected
found:
$guarded)"
}

# At least one output line begins with the given literal prefix.
require_line() {
  local label=$1
  local prefix=$2
  local lines
  mapfile -t lines < <(lines_with_prefix "$prefix")
  if [ "${#lines[@]}" -eq 0 ]; then
    fail "$label (expected a line beginning with: $prefix; found none)"
  fi
}

# No output line begins with the given literal prefix.
forbid_line() {
  local label=$1
  local prefix=$2
  local lines
  mapfile -t lines < <(lines_with_prefix "$prefix")
  if [ "${#lines[@]}" -ne 0 ]; then
    fail "$label (expected no line beginning with: $prefix; found ${#lines[@]})"
  fi
}

# The problem in $out has an axiom record named <name>, <label> naming it in
# a failure.
require_fof_axiom() {
  require_line "$1 axiom $2" "fof('$2', axiom, "
}

# The problem in $out has no axiom record named <name>.
forbid_fof_axiom() {
  forbid_line "$1 axiom $2" "fof('$2', axiom, "
}

# The lines grep selects with the arguments given: none is no error, and
# an error of grep is one.
selected_lines() {
  grep "$@" || [ $? -eq 1 ]
}

# The problem <file> holds exactly <count> records named <name>.
require_records() {
  local found
  found=$(selected_lines -cF "fof('$2', " "$1")
  [ "$found" -eq "$3" ] ||
    fail "$(basename "$1") (expected $3 records $2; found $found)"
}

# Sets line to the one line of the axiom <name> in $out, the output of
# Hammer_transl, up to fresh identifiers (canonical_ids); $current names it
# in a failure.
read_canonical_axiom() {
  read_unique_line "$current axiom $1" "$1: "
  line=$(printf '%s\n' "$unique_line" | canonical_ids line)
}

# The one axiom <name> in $out is <name>: <formula>, up to fresh
# identifiers.
require_canonical_axiom() {
  read_canonical_axiom "$1"
  [ "$line" = "$1: $2" ] ||
    fail "$current (expected, up to fresh identifiers: $1: $2; found: $line)"
}

# Sets line to the one axiom <name> of the bundle of <part> <declaration>,
# up to fresh identifiers.
read_bundle_axiom() {
  bundle "$1" "$2"
  read_canonical_axiom "$3"
}

# The axiom <name> of the bundle of <part> <declaration> is <formula>, up
# to fresh identifiers.
require_bundle_axiom() {
  bundle "$1" "$2"
  require_canonical_axiom "$3" "$4"
}

# The generated binder names of one quantifier, in order of occurrence.
parse_binders() {
  local label=$1
  local text=$2
  local quantifier=$3
  local expected=$4
  local result_name=$5
  local pattern
  local -a parsed
  # The final mapfile assigns in this function's own scope, so a caller array
  # sharing a name with one of the locals would be shadowed rather than set.
  # Reject those names outright rather than mis-parse.
  case "$result_name" in
    label|text|quantifier|expected|result_name|pattern|parsed)
      fail "$label (reserved binder array name: $result_name)" ;;
  esac

  case "$quantifier" in
    universal) pattern='!\[[^ ]+ : \$Any\]' ;;
    existential) pattern='\?\[[^ ]+ : \$Any\]' ;;
    *) fail "$label (unknown binder quantifier: $quantifier)" ;;
  esac
  mapfile -t parsed < <(
    printf '%s\n' "$text" |
      grep -Eo -- "$pattern" |
      sed -E 's/^[!?]\[([^ ]+) : \$Any\]$/\1/'
  )
  if [ "${#parsed[@]}" -ne "$expected" ]; then
    fail "$label (expected $expected $quantifier binders; found ${#parsed[@]})"
  fi
  mapfile -t "$result_name" < <(
    [ "${#parsed[@]}" -eq 0 ] || printf '%s\n' "${parsed[@]}"
  )
}

# Each line of stdin with its fresh identifiers renumbered by order of first
# occurrence, so that two outputs that differ only in fresh identifiers print
# the same.  A fresh identifier is a number from the translator's counter in an
# identifier of one of these forms, where N is that number: a binder of
# Hammer_transl output (var_0_A_N, var_N, XN), a lifted symbol ($_type_N,
# $_case_Corelib.Init.Datatypes.bool$N) or an axiom named after it, which
# continues with one or more "$" suffixes ($_lam_N$lower, $_lam_N$O,
# $_case_Corelib.Init.Specif.sumor$N$inleft$left) or is its definition
# ($_def_$_cast_N), the constant of a primitive value or projection of
# Hammer_transl output (unsupported__N), a variable of a dumped problem
# (Vvar__0__A__N, VXN) or its lifted symbol (c_24__prop__N).  The lift of a
# let, $_let_<binder>_N, holds the binder of the let, itself fresh when it is
# var_<name>_M ($_let_var_0_k_M_N), and both numbers are renumbered.  Only the
# numbers are renumbered, and the rest of the identifier is kept, so that two
# lifts over different inductives, or a lift and an axiom of another lift,
# print differently.  Each number has one replacement, so that identifiers
# made from one number stay related.  With "line", the numbering starts again
# on each line; with "file", it runs through the whole input.  This is the
# canonical form of the output of Hammer_transl, whose identifiers are
# those of the translation; see canon_rules for the others.
canonical_ids() {
  local scope=$1
  awk -v scope="$scope" '
    # The end of the fresh number in the identifier tok, or 0 when tok is not
    # of a fresh form.
    function fresh_end(tok,   len) {
      if (match(tok, /^\$_case_[^$]+\$[0-9]+/) || match(tok, /^\$_[a-z]+_[0-9]+/)) {
        len = RLENGTH
        return (len == length(tok) || substr(tok, len + 1, 1) == "$") ? len : 0
      }
      if (tok ~ /^(var_[0-9]+_.*_[0-9]+|var_[0-9]+|X[0-9]+|unsupported__[0-9]+|V.*__[0-9]+|VX[0-9]+|c_24__[a-z]+__[0-9]+)$/)
        return length(tok)
      return 0
    }
    function renumber_number(num) {
      if (!(num in id)) id[num] = "#" (++n)
      return id[num]
    }
    # The identifier tok with its fresh numbers renumbered.
    function renumber(tok,   len, binder, num) {
      if (index(tok, "$_def_$_") == 1)
        return "$_def_" renumber(substr(tok, 7))
      if (match(tok, /^\$_let_.+_[0-9]+$/)) {
        match(tok, /_[0-9]+$/)
        binder = substr(tok, 7, RSTART - 7)
        num = substr(tok, RSTART + 1)
        if (match(binder, /^var_.+_[0-9]+$/)) {
          match(binder, /[0-9]+$/)
          binder = substr(binder, 1, RSTART - 1) renumber_number(substr(binder, RSTART))
        }
        return "$_let_" binder "_" renumber_number(num)
      }
      len = fresh_end(tok)
      if (len == 0)
        return tok
      match(substr(tok, 1, len), /[0-9]+$/)
      return substr(tok, 1, RSTART - 1) renumber_number(substr(tok, RSTART, RLENGTH)) substr(tok, len + 1)
    }
    scope == "line" { delete id; n = 0 }
    {
      rest = $0; res = ""
      while (match(rest, /[A-Za-z0-9_$.\047]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        before = substr(rest, 1, RSTART - 1)
        rest = substr(rest, RSTART + RLENGTH)
        res = res before renumber(tok)
      }
      print res rest
    }'
}

# Stdin with the numbers in its variable names renumbered by order of first
# occurrence: those of a name that begins with "var_" or with "X" and a
# digit, the names of the binders the cover makes fresh at each use, and
# those of a lift, "$_lam_" and a number, which counts the lifts minted.
canonical_names() {
  awk '
    function renumber(tok,   res, num) {
      res = ""
      while (match(tok, /[0-9]+/)) {
        num = substr(tok, RSTART, RLENGTH)
        if (!(num in id)) id[num] = "#" (++n)
        res = res substr(tok, 1, RSTART - 1) id[num]
        tok = substr(tok, RSTART + RLENGTH)
      }
      return res tok
    }
    {
      rest = $0; res = ""
      while (match(rest, /[A-Za-z0-9_$.\047]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        res = res substr(rest, 1, RSTART - 1)
        rest = substr(rest, RSTART + RLENGTH)
        if (tok ~ /^(var_|X[0-9]|[$]_lam_)/) tok = renumber(tok)
        res = res tok
      }
      print res rest
    }'
}

# The rules of stdin, the lines "rule <formula>", that mention a variable
# outside the scope of its quantifier: a name that begins with "var_" or
# with "X" and a digit, the names the cover binds, read up to a blank, a
# parenthesis, a bracket, a comma or a colon.  The scope of
# "![x : T]: (" or "?[x : T]: (" is up to the parenthesis that closes the
# one after the colon.
open_rules() {
  awk '
    index($0, "rule ") == 1 {
      rest = substr($0, 6); depth = 0; n = 0; free = 0; split("", pending)
      while (rest != "") {
        if (match(rest, /^[!?]\[[^ :\]]+ : /)) {
          pending[depth] = substr(rest, 3, RLENGTH - 5)
        } else if (index(rest, "]: (") == 1 && (depth in pending)) {
          bound[++n] = pending[depth]
          delete pending[depth]
          scope[n] = ++depth
          RLENGTH = 4
        } else if (index(rest, "(") == 1) {
          depth++
          RLENGTH = 1
        } else if (index(rest, ")") == 1) {
          depth--
          while (n > 0 && scope[n] > depth) n--
          RLENGTH = 1
        } else if (match(rest, /^[^][ (),:]+/)) {
          tok = substr(rest, 1, RLENGTH)
          if (tok ~ /^(var_|X[0-9])/) {
            known = 0
            for (i = 1; i <= n; i++) if (bound[i] == tok) known = 1
            if (!known) free = 1
          }
        } else {
          RLENGTH = 1
        }
        rest = substr(rest, RLENGTH + 1)
      }
      if (free) print
    }'
}

# The lines of <file> up to fresh identifiers.  A bundle is printed in the
# order of the names of its axioms, which hold fresh identifiers, so the
# lines are first put in the order of their text without digits.
lines_by_skeleton() {
  awk '{ key = $0; gsub(/[0-9]+/, "", key); print key "\t" $0 }' "$1" |
    sort -s -t "$(printf '\t')" -k1,1 | cut -f2- | canonical_ids file
}

# The typing axiom of <constant> in the output <off>, translated with Hammer
# AppliedTyping unset, is "$_typeof_<constant>: <formula>" up to fresh
# identifiers, and <off> has no applied typing axiom of <constant>.
require_unset_typing() {
  local constant=$1 off=$2 formula=$3
  local out=$off expected
  expected="\$_typeof_$constant: $formula"
  read_unique_line "typing of $constant with Hammer AppliedTyping unset" "\$_typeof_$constant: "
  [ "$(printf '%s\n' "$unique_line" | canonical_ids line)" = "$(printf '%s\n' "$expected" | canonical_ids line)" ] ||
    fail "typing of $constant with Hammer AppliedTyping unset ($unique_line; expected up to fresh identifiers: $expected)"
  forbid_line "applied typing of $constant with Hammer AppliedTyping unset" "\$_typeof_$constant\$applied: "
}

# Sets typing_formula to the formula of the typing axiom of <constant> in the
# output <file>.
read_typing_formula() {
  local out=$2
  read_unique_line "typing of $1 in $2" "\$_typeof_$1: "
  typing_formula=${unique_line#*: }
}

# A constant whose type has erasable content: its typing axiom in the output
# <off>, translated with Hammer AppliedTyping unset, is the conjunction of its
# typing axiom and its applied typing axiom in the output <default>, up to
# fresh identifiers, and <off> has no applied typing axiom of <constant>.
require_joined_typing() {
  local constant=$1 default=$2 off=$3 membership
  read_typing_formula "$constant" "$default"
  membership=$typing_formula
  read_typing_formula "$constant\$applied" "$default"
  require_unset_typing "$constant" "$off" "((& @ $membership) @ $typing_formula)"
}

# A constant whose type is a product without erasable content: its typing
# axiom in the output <off>, translated with Hammer AppliedTyping unset, is
# its typing axiom in the output <default>, its membership alone, up to fresh
# identifiers, and <off> has no applied typing axiom of <constant>.
require_membership_typing() {
  local constant=$1 default=$2 off=$3
  read_typing_formula "$constant" "$default"
  require_unset_typing "$constant" "$off" "$typing_formula"
}

# Every lifted symbol that the Hammer_transl output in $out defines is
# mentioned by an axiom that is neither one of its definitions, nor a link
# equation, nor a membership bridge.  A symbol S beginning with "$_" is defined
# by an axiom named S, S$<suffix> or $_def_S whose formula mentions S.
require_lifts_used() {
  local label=$1
  local unused
  unused=$(awk '
    function defines(name, sym) {
      return name == sym || index(name, sym "$") == 1 || name == "$_def_" sym
    }
    {
      i = index($0, ": ")
      name[NR] = substr($0, 1, i - 1)
      rest = substr($0, i + 2)
      while (match(rest, /\$_[A-Za-z0-9_$.\047]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        rest = substr(rest, RSTART + RLENGTH)
        mentions[NR, tok] = 1
        symbols[tok] = 1
      }
    }
    END {
      for (sym in symbols) {
        defined = used = 0
        for (k = 1; k <= NR; k++) {
          if (!((k, sym) in mentions)) continue
          if (defines(name[k], sym)) defined = 1
          else if (index(name[k], "$_link_") != 1 && index(name[k], "$_member_") != 1) used = 1
        }
        if (defined && !used) print sym
      }
    }' "$out" | sort)
  [ -z "$unused" ] ||
    fail "$label (defined lifted symbols that no other axiom mentions: ${unused//$'\n'/ })"
}

require_text() {
  local label=$1
  local text=$2
  local needle=$3
  if [[ "$text" != *"$needle"* ]]; then
    fail "$label (missing fixed text: $needle)"
  fi
}

forbid_text() {
  local label=$1
  local text=$2
  local needle=$3
  if [[ "$text" == *"$needle"* ]]; then
    fail "$label (unexpected fixed text: $needle)"
  fi
}

require_text_count_exact() {
  local label=$1
  local text=$2
  local needle=$3
  local expected=$4
  local count
  count=$(printf '%s\n' "$text" | { grep -Fo -- "$needle" || true; } | wc -l)
  if [ "$count" -ne "$expected" ]; then
    fail "$label (expected $expected occurrences of $needle; found $count)"
  fi
}

# The lines Hammer_spec_stats prints where the covers <n>... are computed
# and no template of a local fact is started, joined by blanks.
cover_stats() {
  local n line=
  for n in "$@"; do
    line="$line${line:+ }covers=$n hyp_templates=0"
  done
  printf '%s\n' "$line"
}

# The helpers below read the parts of the output of a file that translates
# families with the rules at the patterns of their covers, each saved as
# $scratch/<part> (see make_scratch_dir).  Hammer_transl prints an axiom a
# line, "<name>: <formula>"; a rule at a pattern is named
# $_inversion_<family>$<n>, n the ordinal of its leaf.

# Saves the part <part> of the output <all>, the section after the line
# "<marker><part>" (see select_section), as $scratch/<part>.
save_rule_part() {
  select_section "$1" "$2" "$3"
  cp "$out" "$scratch/$3"
}

# The rules of the part <part>, the lines of its rules at patterns.
rules() {
  grep -E '^\$_inversion_[^ ]*\$[0-9]+: ' "$scratch/$1" || true
}

# The names of the rules of <family> in the part <part>, on one line.
rule_names() {
  rules "$1" | awk -v f="\$_inversion_$2\$" '
    index($0, f) == 1 {
      printf "%s%s", sep, substr($0, 1, index($0, ": ") - 1); sep = " "
    }'
}

# The formula of the axiom <name> in the part <part>.
formula() {
  awk -v head="$2: " '
    index($0, head) == 1 { print substr($0, length(head) + 1) }' "$scratch/$1"
}

# The formula <formula> without its outer universal binders.
body() {
  local rest=$1
  while [[ $rest =~ ^\!\[[^]]*\]:\ \((.*)\)$ ]]; do
    rest=${BASH_REMATCH[1]}
  done
  printf '%s\n' "$rest"
}

# The rules and the covers printed in the parts <part>..., each after the
# line "<marker><part>", up to fresh identifiers.
pinned_rules() {
  local marker=$1
  local part
  shift
  for part in "$@"; do
    echo "$marker$part"
    awk '/^\$_inversion_[^ ]*\$[0-9]+: / ||
         /^(spec_cover|positions|leaf|rule|family|not eligible)[: ]/' \
      "$scratch/$part"
  done | canonical_ids line
}

# Every rule of the part <part> is closed, and the family of each rule has
# exactly one generic inverse in the part, printed before its rules.
require_rules_after_inverse() {
  local part=$1
  local family inverse
  current=$part
  rules "$part" | sed 's/^[^ ]*: /rule /' | open_rules > "$scratch/open"
  [ ! -s "$scratch/open" ] ||
    fail "$part (rules with a free variable: $(head -n 1 "$scratch/open"))"
  for family in $(rules "$part" |
                  sed -E 's/^\$_inversion_(.*)\$[0-9]+: .*/\1/' | sort -u); do
    inverse="\$_inversion_$family: "
    [ "$(grep -cF -- "$inverse" "$scratch/$part")" -eq 1 ] ||
      fail "$part ($family has not one generic inverse)"
    awk -v inv="$inverse" -v rule="\$_inversion_$family\$" '
      index($0, inv) == 1 { seen = 1 }
      index($0, rule) == 1 && !seen { bad = 1 }
      END { exit bad }' "$scratch/$part" ||
      fail "$part (a rule of $family before its generic inverse)"
  done
}

# The translation with the rules states no axiom that it does not state
# without them but the rules: the axioms of the part <on>, rules left out,
# are those of the part <off>, up to fresh identifiers, and <off> holds a
# lift, so that the comparison sees the lifts a leaf adds.
require_only_rules_added() {
  local off=$1
  local on=$2
  current=$off
  grep -Ev '^\$_inversion_[^ ]*\$[0-9]+: ' "$scratch/$on" |
    canonical_ids line > "$scratch/$on-norules"
  canonical_ids line < "$scratch/$off" > "$scratch/$off-canonical"
  diff -u "$scratch/$off-canonical" "$scratch/$on-norules" >&2 ||
    fail "$off (the bundles with the rules state more than the rules)"
  grep -q '^\$_lam_' "$scratch/$off" ||
    fail "$off (no lift in the bundles: the comparison checks nothing)"
}

# Set, unset and set again in one process gives the translation of the
# first use of the process: the part <again> is the part <first>, up to
# fresh identifiers.
require_first_translation() {
  canonical_ids line < "$scratch/$1" > "$scratch/$1-canonical"
  canonical_ids line < "$scratch/$2" > "$scratch/$2-canonical"
  diff -u "$scratch/$1-canonical" "$scratch/$2-canonical" >&2 ||
    fail "$2 (differs from the first translation of the process)"
}

# The first cover of <family> in the part <part>, up to fresh
# identifiers, without its totals.
cover_of() {
  awk -v head="spec_cover $2" '
    index($0, "spec_cover ") == 1 { inside = ($0 == head && !done) }
    inside && index($0, "family ") == 1 { inside = 0; done = 1 }
    inside' "$scratch/$1" | canonical_ids line
}

# The records of the problem <file>, each with its numbers renumbered by
# order of first occurrence in the record, sorted, so that two problems
# that differ only in the fresh identifiers of their records print the
# same.  In a formula an identifier is written with "__" for "_" and "_"
# and two hexadecimal digits for another character ("_24" for "$"); those
# digits are read first and spelled with letters, so that no number is
# taken for a part of one.  The name of a record is written as it is.
canonical_problem() {
  awk '
    function spelled(hex,   i, res) {
      res = ""
      for (i = 1; i <= 2; i++)
        res = res substr("ghijklmnopqrstuv",
                         index("0123456789abcdef", substr(hex, i, 1)), 1)
      return res
    }
    {
      head = ""; body = $0
      if (match($0, /^fof\(\047[^\047]*\047, [a-z]+, /)) {
        head = substr($0, 1, RLENGTH); body = substr($0, RLENGTH + 1)
      }
      gsub(/__/, "~", body)
      res = ""
      while (match(body, /_[0-9a-f][0-9a-f]/)) {
        res = res substr(body, 1, RSTART) spelled(substr(body, RSTART + 1, 2))
        body = substr(body, RSTART + 3)
      }
      rest = head res body; res = ""; n = 0; split("", id)
      while (match(rest, /[0-9]+/)) {
        num = substr(rest, RSTART, RLENGTH)
        if (!(num in id)) id[num] = "#" (++n)
        res = res substr(rest, 1, RSTART - 1) id[num]
        rest = substr(rest, RSTART + RLENGTH)
      }
      print res rest
    }' "$1" | LC_ALL=C sort
}

# The names of the records of the problem <file>, but the rules at
# patterns, with every number replaced by "#", sorted.
record_names() {
  grep -o "^fof('[^']*'" "$1" | sed "s/^fof('//; s/'\$//" |
    grep -Ev '^\$_inversion_.*\$[0-9]+$' | sed -E 's/[0-9]+/#/g' | sort
}

# The axioms of the problem <file> whose names begin with
# $_inversion_<family>, the generic inverse and the rules of <family>, each
# with its variables, the names beginning with "V", numbered by order of
# first occurrence.  The canonical form of the rules for the checks that
# run without a prover and so without Python, where canon_rules may not
# be called; it leaves the minted numbers of constants as they are.
inversion_records() {
  grep -F "fof('\$_inversion_$2" "$1" | awk '
    {
      rest = $0; res = ""; n = 0; split("", id)
      while (match(rest, /[A-Za-z0-9_]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        res = res substr(rest, 1, RSTART - 1)
        rest = substr(rest, RSTART + RLENGTH)
        if (tok ~ /^V/) {
          if (!(tok in id)) id[tok] = "V" (++n)
          tok = id[tok]
        }
        res = res tok
      }
      print res rest
    }'
}
