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
