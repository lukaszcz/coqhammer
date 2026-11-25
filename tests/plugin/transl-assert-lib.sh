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

# Every output line beginning with the given literal prefix.
lines_with_prefix() {
  awk -v prefix="$1" 'index($0, prefix) == 1' "$out"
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
# $_case_Corelib.Init.Specif.sumor$N$inleft$left), a variable of a dumped
# problem (Vvar__0__A__N, VXN) or its lifted symbol (c_24__prop__N).  Only the
# number is renumbered, and the rest of the identifier is kept, so that two
# lifts over different inductives, or a lift and an axiom of another lift,
# print differently.  Each number has one replacement, so that identifiers
# made from one number stay related.  With "line", the numbering starts again
# on each line; with "file", it runs through the whole input.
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
      if (tok ~ /^(var_[0-9]+_.*_[0-9]+|var_[0-9]+|X[0-9]+|V.*__[0-9]+|VX[0-9]+|c_24__[a-z]+__[0-9]+)$/)
        return length(tok)
      return 0
    }
    scope == "line" { delete id; n = 0 }
    {
      rest = $0; res = ""
      while (match(rest, /[A-Za-z0-9_$.\047]+/)) {
        tok = substr(rest, RSTART, RLENGTH)
        before = substr(rest, 1, RSTART - 1)
        rest = substr(rest, RSTART + RLENGTH)
        len = fresh_end(tok)
        if (len > 0) {
          match(substr(tok, 1, len), /[0-9]+$/)
          num = substr(tok, RSTART, RLENGTH)
          if (!(num in id)) id[num] = "#" (++n)
          tok = substr(tok, 1, RSTART - 1) id[num] substr(tok, len + 1)
        }
        res = res before tok
      }
      print res rest
    }'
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
