#!/usr/bin/env bash
set -euo pipefail

out=$1
assert_context="constructor search blacklist"
. "$(dirname "$0")/transl-assert-lib.sh"

require_line "identity equation" '$_def_erasure_blacklist.blkt_id:'
require_line "identity typing" '$_typeof_erasure_blacklist.blkt_id:'
forbid_line "hidden constructor injectivity" '$_inj_erasure_blacklist.BlktHidden:'
forbid_line "incomplete constructor discrimination" '$_discrim_erasure_blacklist.'
forbid_line "incomplete data inverse" '$_inversion_erasure_blacklist.blkt_box:'

visible=$(get_unique_line "visible match branch" '$_def_erasure_blacklist.blkt_digit$BlktVisible:')
require_text "visible constructor keeps its own branch" "$visible" \
  'erasure_blacklist.BlktVisible) = Corelib.Init.Datatypes.O'
forbid_line "hidden match branch" '$_def_erasure_blacklist.blkt_digit$BlktHidden:'
forbid_line "incomplete propositional bounds" '$_def_erasure_blacklist.blkt_prop$'

sample=$(get_unique_line "all constructors hidden" '$_typeof_erasure_blacklist.blkt_sample:')
require_text "inhabited box retains ordinary membership" "$sample" \
  '(($HasType @ erasure_blacklist.blkt_sample) @ erasure_blacklist.blkt_box)'

require_line "actual proof at index one" 'erasure_blacklist.blkt_one:'
# The family was translated twice. Only the unfiltered run gets an inverse.
inverse=$(get_unique_line "complete predicate inverse" '$_inversion_erasure_blacklist.blkt_mark:')
require_text "both alternatives restored" "$inverse" '(| @'
require_text "hidden successor index restored" "$inverse" \
  '(Corelib.Init.Datatypes.S @ Corelib.Init.Datatypes.O)'
