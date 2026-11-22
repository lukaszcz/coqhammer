#!/usr/bin/env bash
set -euo pipefail

out=$1
assert_context="constructor search blacklist"
. "$(dirname "$0")/transl-assert-lib.sh"

require_line "identity equation" '$_def_erasure_blacklist.blkt_id:'
require_line "identity typing" '$_typeof_erasure_blacklist.blkt_id:'
forbid_line "hidden constructor injectivity" '$_inj_erasure_blacklist.BlktHidden:'
forbid_line "hidden box constructor discrimination" '$_discrim_erasure_blacklist.BlktHidden$'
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

# All three unordered pairs exist without the blacklist. Only the two
# visible constructors also get a discrimination axiom in the filtered run.
prefix='$_discrim_erasure_blacklist.Blkt'
get_unique_line "first and middle" "${prefix}First\$erasure_blacklist.BlktHiddenMiddle:" > /dev/null
get_unique_line "middle and last" "${prefix}HiddenMiddle\$erasure_blacklist.BlktLast:" > /dev/null
mapfile -t visible_pair < <(lines_with_prefix "${prefix}First\$erasure_blacklist.BlktLast:")
[[ ${#visible_pair[@]} == 2 ]] || fail "expected first/last discrimination in both runs"

# The complete family uses eleven codes. The filtered family uses ten codes
# with the same bits, including those after the hidden constructor.
family=erasure_blacklist.blkt_codes
code_prefix="\$_ctor_code_$family\$erasure_blacklist."
bit_prefix="\$_ctor_bit_$family\$"
constructors=(BlktCodeZero BlktHiddenCode BlktCodeData BlktCodeImpossible
              BlktCodeFour BlktCodeFive BlktCodeSix BlktCodeSeven BlktCodeEight
              BlktCodeNine BlktCodeTen)
mapfile -t compact_codes < <(lines_with_prefix "$code_prefix")
[[ ${#compact_codes[@]} == 21 ]] || fail "expected eleven complete and ten filtered codes"
forbid_line "compact family pairwise axioms" '$_discrim_erasure_blacklist.BlktCode'
forbid_line "hidden compact constructor pairwise axioms" '$_discrim_erasure_blacklist.BlktHiddenCode$'

for ordinal in "${!constructors[@]}"; do
  constructor=${constructors[$ordinal]}
  mapfile -t codes < <(lines_with_prefix "$code_prefix$constructor:")
  expected_runs=2
  if [[ $constructor == BlktHiddenCode ]]; then expected_runs=1; fi
  [[ ${#codes[@]} == "$expected_runs" ]] || fail "unexpected code count for $constructor"

  for run in "${!codes[@]}"; do
    code=${codes[$run]}
    term=erasure_blacklist.$constructor
    if [[ $constructor == BlktCodeData ]]; then
      parse_binders "data field" "$code" universal 1 data_vars
      data=${data_vars[0]}
      term="($term @ $data)"
      if [[ $run == 0 ]]; then
        forbid_text "unconditional data code" "$code" '(=> @'
      else
        require_text "data type guard" "$code" \
          "(=> @ ((\$HasType @ $data) @ Corelib.Init.Datatypes.nat))"
        require_text "proof field guard" "$code" "(=> @ (erasure_blacklist.blkt_mark @ $data))"
      fi
    elif [[ $constructor == BlktCodeImpossible ]]; then
      parse_binders "erased impossible proof field" "$code" universal 0 proof_vars
      if [[ $run == 0 ]]; then
        forbid_text "unconditional impossible constructor code" "$code" '(=> @'
      else
        require_text "impossible constructor guard" "$code" '(=> @ $False)'
      fi
    fi

    require_text_count_exact "$constructor code width" "$code" "$bit_prefix" 4
    for bit in 0 1 2 3; do
      atom="($bit_prefix$bit @ $term)"
      require_text_count_exact "$constructor bit $bit" "$code" "$atom" 1
      if (( ordinal & (1 << bit) )); then
        forbid_text "$constructor bit $bit is set" "$code" "(~ @ $atom)"
      else
        require_text "$constructor bit $bit is clear" "$code" "(~ @ $atom)"
      fi
    done
  done
done

# The FOF encoder must keep the private relations independent of happ.
out=$2
forbid_line "constructor bit application bridge" "fof('\$adef_\$_ctor_bit_"
zero_code=$(get_unique_line "FOF code for ordinal zero" "fof('\$_ctor_code_$family\$erasure_blacklist.BlktCodeZero', axiom, ")
for bit in 0 1 2 3; do
  require_text "FOF unary constructor bit $bit" "$zero_code" \
    "c_24__ctor__bit__erasure__blacklist_2eblkt__codes_24$bit(cerasure__blacklist_2eBlktCodeZero)"
done
