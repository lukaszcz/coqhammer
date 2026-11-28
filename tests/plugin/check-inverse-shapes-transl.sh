#!/usr/bin/env bash
# Checks the output of inverse_shapes_transl.v ($1).  The output is split at
# the lines "inverse_shapes: <part> <declaration>" the file prints.
set -euo pipefail

all=$1
assert_context=inverse_shapes_transl
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"

make_scratch_dir

# Each marker line followed by the inverses of its part, up to fresh
# identifiers, is inverse_shapes_transl.expected: a family with no
# constructor has none, and each other family has one.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
expected=$here/inverse_shapes_transl.expected
awk 'index($0, "inverse_shapes: ") == 1 || index($0, "$_inversion_") == 1' \
  "$all" | canonical_ids line > "$scratch/inverses"
diff -u "$expected" "$scratch/inverses" >&2 ||
  fail "inverses (differ from $expected up to fresh identifiers)"

echo "inverse shapes translation assertions passed"
