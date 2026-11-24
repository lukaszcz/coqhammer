#!/usr/bin/env bash
# Helpers shared by the shell tests of the eval harness.

# Print the definition of the shell function NAME from SCRIPT, for a test to
# eval and exercise without running the script itself.
extract_shell_function() {
  awk -v name="$2" '
    $0 == name "() {" { inside = 1 }
    inside { print }
    inside && $0 == "}" { exit }
  ' "$1"
}
