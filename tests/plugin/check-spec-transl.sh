#!/usr/bin/env bash
# Asserts on the outputs spec_transl.v writes to spec_transl.d/: on the form
# the translation options give the axioms, with has/lacks, and on what the
# axioms state, with holds and fails: entails and not_entails of
# transl-meaning-lib.sh, which run the provers and which SHAPES_ONLY=1 skips.
# has and lacks name an output, which must not be empty, and an extended
# regular expression that
# some line, renamed by canon_lines, must or must not match; in it %D, %M and
# %N stand for the module prefixes spec_defs., spec_transl. and
# Corelib.Init.Datatypes.  In a formula, {D.x}, {M.x} and {N.x} stand for
# {spec_defs.x}, {spec_transl.x} and {Corelib.Init.Datatypes.x}.
set -eu
dir=${1:-spec_transl.d}
assert_context=spec_transl
# shellcheck source=tests/plugin/transl-meaning-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-meaning-lib.sh"
status=0

matches() {
  local regex=$2
  regex=${regex//%D/spec_defs\\.}
  regex=${regex//%M/spec_transl\\.}
  regex=${regex//%N/Corelib\\.Init\\.Datatypes\\.}
  [ -s "$dir/$1" ] || { meaning_fail "$1 is missing or empty"; return 2; }
  canon_lines "$dir/$1" | grep -Eq -- "$regex"
}
has() { matches "$1" "$3" || meaning_fail "$2 ($1 has no line matching $3)" || status=1; }
lacks() {
  local found=0
  matches "$1" "$3" || found=$?
  [ "$found" -ne 0 ] || meaning_fail "$2 ($1 has a line matching $3)" || status=1
  [ "$found" -ne 2 ] || status=1
}
# ask CHECK PROBLEM AXIOMS LABEL FORMULA...: CHECK with the prefixes expanded.
ask() {
  local i
  local -a args=("$@")
  [ -z "${SHAPES_ONLY:-}" ] || return 0
  for ((i = 4; i < ${#args[@]}; i += 2)); do
    args[i]=${args[i]//\{D./\{spec_defs.}
    args[i]=${args[i]//\{M./\{spec_transl.}
    args[i]=${args[i]//\{N./\{Corelib.Init.Datatypes.}
  done
  "$1" "$dir/$2" "$3" "${args[@]:3}" || status=1
}
holds() { ask entails "$@"; }
fails() { ask not_entails "$@"; }
# The lines of $2 that contain $1, renamed together.
lines() { grep -F -- "$1" "$dir/$2" | canon_names; }
same() {
  [ -n "$(lines "$2" "$3")" ] && [ "$(lines "$2" "$3")" = "$(lines "$2" "$4")" ] ||
    meaning_fail "$1 ($3 and $4 differ on the lines with $2)" || status=1
}

# InversionGuardOmission: the inverse of ev has the bare ev premise, and the
# typing guard of the index when unset.
has d_ev.out "the inverse omits the guard of the index" \
  '^\$_inversion_%Dev: !\[[^]]*\]: \(\(\(=> @ \(%Dev @'
has guards_ev.out "unset, the inverse guards the index" \
  '^\$_inversion_%Dev: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Nnat\)\) @ \(\(=> @ \(%Dev @'
# ClosureGuards: each universal of the inverse of vec is guarded by its type.
lacks d_vec.out "unset, the inverse has no closure guards" \
  '^\$_inversion_%Dvec: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ Type\)\) @ !\['
has closure_vec.out "the inverse has closure guards" \
  '^\$_inversion_%Dvec: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ Type\)\) @ !\['
# InversionSimplification: the index equal to a constructor argument is
# substituted instead of being bound by an existential.
lacks d_tagged.out "the inverse substitutes the index" '^\$_inversion_%Mtagged: .*\?\['
has unsimpl_tagged.out "unset, the inverse binds the index" '^\$_inversion_%Mtagged: .*\?\['
lacks d_lk.out "an alternative without index equations has no trivial conjunct" \
  '^\$_inversion_%Mlk: .*\$True'
# AppliedTyping: a function has a typing axiom for its applications.  Unset,
# a type with erasable content keeps its applied typing in the typing axiom.
has d_S.out "a constructor has its applied typing" '^\$_typeof_%NS\$applied:'
has unapplied_S.out "unset, a constructor has its typing" '^\$_typeof_%NS:'
lacks unapplied_S.out "unset, a constructor has no applied typing" '^\$_typeof_%NS\$applied:'
has facts.p "a hypothesis has its applied typing" "^fof\\('\\\$_typeof_g\\\$applied', axiom,"
lacks noapplied.p "unset, a hypothesis has no applied typing" "^fof\\('\\\$_typeof_g\\\$applied',"
# Unset, a type with erasable content has its membership and its applied
# typing conjoined under the one typing axiom.
holds unapplied_fb.p '^\$_typeof_spec_transl\.fb$' \
  "unset, the typing of a function on a subset states its membership" \
  '{$_arrow_$t}({Corelib.Init.Specif.sig_$a2}({N.nat}, {$_lam_1}), {N.bool}, {M.fb})' \
  "unset, the typing of a function on a subset states its applied typing" \
  '![X]: ({Corelib.Init.Specif.sig_$t}({N.nat}, {$_lam_1}, X) => {N.bool_$t}({M.fb_$a1}(X)))'
# MutualFixpoints: the equations of even call the global odd, whose
# equations the problem of even states, and a fresh copy of odd when unset.
holds even.p '^\$_def_spec_transl\.(even|odd)\$' \
  "the equations of even call the global odd" \
  '![X]: ({M.even_$a1}({N.S_$a1}(X)) = {M.odd_$a1}(X))' \
  "the problem of even states the equations of odd" \
  '![X]: ({M.odd_$a1}({N.S_$a1}(X)) = {M.even_$a1}(X))'
has unmutual_even.out "unset, the equations of even call a fresh copy of odd" \
  '^\$_def_%Meven\$S: .* = \(\$_fix_1_[^ ]*odd @'
# IndexTerms: a computed constructor index stays a term.
has d_app3.out "the inverse states the computed index" \
  '^\$_inversion_%Mapp3: .* = \(%NS @ \(\(Corelib\.Init\.Nat\.add @'
has unindexed_app3.out "unset, the inverse lifts the computed index" \
  '^\$_inversion_%Mapp3: .* = \(%NS @ \(\(\(\$_fix_1_[^ ]* @'
lacks unindexed_app3.out "unset, the inverse does not state the computed index" \
  '^\$_inversion_%Mapp3: .* = \(%NS @ \(\(Corelib\.Init\.Nat\.add @'
# The guards at an enumeration are the membership atom of its type, whose
# definition, stated once, states its constructors with no trivial conjunct.
has d_fc_ax.out "the guards at an enumeration are its membership atoms" \
  '^%Mfc_ax: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Mcodes\)\) @ !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Mcodes\)\)'
lacks d_fc_ax.out "the membership definition has no trivial conjunct" '^\$_member_.*\$True'
[ "$(grep -c '^\$_member_' "$dir/d_fc_ax.out")" = 1 ] ||
  meaning_fail "the two guards at codes share one membership definition" || status=1
codes_def='![X]: ({M.codes_$t}(X) <=> (X = {M.Code0} | X = {M.Code1} | X = {M.Code2} | X = {M.Code3} | X = {M.Code4} | X = {M.Code5} | X = {M.Code6} | X = {M.Code7} | X = {M.Code8} | X = {M.Code9}))'
holds fc_ax.p '^\$_member_' \
  "the membership definition of an enumeration states its constructors" "$codes_def"
# A type that occurs as a term has the membership definition of its instance.
holds q_bool.p '^\$_member_' "the membership definition of bool" \
  '![X]: ({N.bool_$t}(X) <=> (X = {N.true} | X = {N.false}))'
holds q_empty.p '^(\$_member_|_HAMMER_COQ_FALSE$)' "the membership definition of Empty_set" \
  '![X]: ~ {N.Empty_set_$t}(X)'
# A type converted to propositions lifted at each occurrence has none: no
# guard can share its instance.
has d_q_dec.out "q_dec states its sumbool" '^%Mq_dec: .*Corelib\.Init\.Specif\.sumbool'
lacks d_q_dec.out "a sumbool of lifted propositions has no membership definition" '^\$_member_'
# A let lifted within the shared lift of a predicate does not: where that
# lift is built, the guard of sl is the membership atom of the subset and
# q_sl states its definition.
has d_sl.out "a let inside a shared lift keeps the subset atom as the guard" \
  '^\$_typeof_%Msl: \(\(\$HasType @ %Msl\) @ \(\(Corelib\.Init\.Specif\.sig @'
has d_q_sl.out "a let inside a shared lift keeps the membership definition" \
  '^\$_member_[^:]*: !\[[^]]*\]: \(\(\(<=> @ \(\(\$HasType @ [^)]*\) @ \(\(Corelib\.Init\.Specif\.sig @'
# Nor does a let that the subset mentions as written.
has d_q_let.out "a subset mentioning a let symbol keeps its membership definition" \
  '^\$_member_[^:]*: .*\(\(\$HasType @ [^)]*\) @ \(\(Corelib\.Init\.Specif\.sig @ \$_let_'
# A case lifted apart, on a proof, still does.
has d_q_case.out "q_case mentions the case lifted on its proof" '^%Mq_case: .*\(%MWr @ \(\$_case_'
lacks d_q_case.out "a case lifted on a proof has no membership definition" \
  '^\$_member_[^:]*: .*\(\$HasType @ [^)]*\) @ \(%MWr @'
# PredicatePatternRules: the inversion of ev at 1 and at S (S n), the same
# with 16 and with 128 selected premises.
lacks d_ev.out "unset, ev has no rules" '^\$_inversion_%Dev\$'
holds rules16.p '^\$_inversion_spec_defs\.ev\$' \
  "the rule of ev at 1" '~ {D.ev_$a1}({N.S_$a1}({N.O}))' \
  "the rule of ev at S (S n)" '![X]: ({D.ev_$a1}({N.S_$a1}({N.S_$a1}(X))) => {D.ev_$a1}(X))'
fails rules16.p '^\$_inversion_spec_defs\.ev\$' "the rules of ev hold only at their patterns" \
  '![X]: ~ {D.ev_$a1}(X)'
same "the rules of ev do not depend on the premises" \
  "fof('\$_inversion_spec_defs.ev" rules16.p rules128.p
# The proof parameter refl0 of the constructors is erased, so at_refl has a rule
# at each.
has rules_at_refl.out "a family indexed by a proof has its inverse" '^\$_inversion_%Mat_refl:'
has rules_at_refl.out "a family indexed by a proof has a rule" '^\$_inversion_%Mat_refl\$'
# The declared type of huge2 is over the work of a split below the first:
# huge has the rule at S x and none deeper.
has rules_huge.out "huge has the rule at S x" \
  '^\$_inversion_%Mhuge\$[0-9]+: !\[[^]]*\]: \(\(\(=> @ \(%Mhuge @ \(%NS @ var_[^ ()]*\)\)\)'
lacks rules_huge.out "huge has no rule below S x" '^\$_inversion_%Mhuge\$[0-9]+: .*\(%Mhuge @ \(%NS @ \(%NS @'
# DataPatternRules: the inversion of vec at 0 and of fin at 0.
lacks d_vec.out "unset, vec has no rules" '^\$_inversion_%Dvec\$'
holds drules_vec.p '^\$_inversion_spec_defs\.vec\$' \
  "the rule of vec at 0" '![A, X]: ({D.vec_$t}(A, {N.O}, X) => X = {D.vnil_$a1}(A))'
fails drules_vec.p '^\$_inversion_spec_defs\.vec\$' "the rule of vec holds only at 0" \
  '![A, N, X]: ({D.vec_$t}(A, N, X) => X = {D.vnil_$a1}(A))'
holds drules_fin.p '^\$_inversion_spec_defs\.fin\$' \
  "the rule of fin at 0" '![X]: ~ {D.fin_$t}({N.O}, X)'
fails drules_fin.p '^\$_inversion_spec_defs\.fin\$' "the rule of fin holds only at 0" \
  '![N, X]: ~ {D.fin_$t}(N, X)'
# LocalFacts: the inversion of a hypothesis, ev n from ev (S (S n)), False
# from fin 0, and the cases of fin k from k = S m.
holds facts.p '^\$_hinv_h\$' "the local fact of ev (S (S n))" '{D.ev_$a1}({n})'
holds facts.p '^\$_hinv_x\$' "the local fact of fin 0" 'p({$False})'
holds facts.p '^\$_hinv_y\$' "the local fact of fin k at k = S m" \
  '{y} = {D.F1_$a1}({m}) | ?[Z]: {y} = {D.FS_$a2}({m}, Z)'
fails facts.p '^\$_hinv_y\$' "the local fact of fin k at k = S m keeps the case F1" \
  '?[Z]: {y} = {D.FS_$a2}({m}, Z)' \
  "the local fact of fin k at k = S m keeps the case FS" '{y} = {D.F1_$a1}({m})'
lacks nofacts.p "unset, no local facts" "^fof\\('\\\$_hinv_"
# The field P Q of some_pred applies the quantifier that h gives for P.
has quantifier.p "the local fact of a family at a quantifier" "^fof\\('\\\$_hinv_h"
# A proof at the index A of tyidx stays as an argument: t states its fact.
holds tyidx.p '^\$_hinv_t\$' "the local fact of a proof-indexed family" \
  '{M.tyidx_$a3}({M.R}, c_24Proof, {N.O})'
# The declarations of huge are over the work of a local fact: h states none,
# g its own.
lacks huge.p "a local fact over the work has none" "^fof\\('\\\$_hinv_h"
holds huge.p '^\$_hinv_g\$' "a local fact beside one over the work" '{D.ev_$a1}({n})'
# The facts of h1 and h2 are the same but for their bound variables: only
# the first is stated.
has repeated.p "the first of two equal facts is stated" "^fof\\('\\\$_hinv_h1[^']*', axiom, \\?\\["
lacks repeated.p "a repeated fact is left out" "^fof\\('\\\$_hinv_h2"
# A family with eight or more constructors has constructor codes.
has d_codes.out "a family of ten constructors has constructor codes" \
  '^\$_ctor_code_%Mcodes\$%MCode9:'
# A proof at an index whose type is a match returning Type: the inverse of
# mixed is stated.
has d_mixed.out "a family indexed by a match on a sort has its inverse" '^\$_inversion_%Mmixed:'
# Primitive arrays, with a nested, an empty and a default element.
holds arr.p '^\$_def_' "an array literal is made and set" \
  '![N]: {M.arr_$a1}(N) = {Corelib.Array.PrimArray.set_$a4}({Corelib.Array.PrimArray.array_$a1}({N.nat}), {Corelib.Array.PrimArray.make_$a3}({Corelib.Array.PrimArray.array_$a1}({N.nat}), {$int_1}, {Corelib.Array.PrimArray.make_$a3}({N.nat}, {$int_0}, N)), {$int_0}, {Corelib.Array.PrimArray.set_$a4}({N.nat}, {Corelib.Array.PrimArray.make_$a3}({N.nat}, {$int_2}, {N.O}), {$int_0}, N))'
# Primitive integers, floats and strings.
holds lit_ax.p '^(spec_transl\.lit_ax|_HAMMER_COQ_LITERAL_[0-9]+)$' \
  "a primitive literal is a constant of its type, distinct from the others" \
  '({M.lit_$a3}({$int_5}, {$float_0.5}, {$string_a b}) => {M.lit_$a3}({$int_5}, {$float_1}, {$string_a b})) & {Corelib.Numbers.Cyclic.Int63.PrimInt63.int_$t}({$int_5}) & {Corelib.Floats.PrimFloat.float_$t}({$float_0.5}) & {Corelib.Strings.PrimString.string_$t}({$string_a b}) & {$float_0.5} != {$float_1}'
holds op_ax.p '^_HAMMER_COQ_LITERAL_[0-9]+$' \
  "a nested operation on integers equals its value" \
  '{Corelib.Numbers.Cyclic.Int63.PrimInt63.add_$a2}({Corelib.Numbers.Cyclic.Int63.PrimInt63.mul_$a2}({$int_2}, {$int_3}), {$int_1}) = {$int_7}' \
  "an operation on strings equals its value" \
  '{Corelib.Strings.PrimString.cat_$a2}({$string_a}, {$string_b}) = {$string_ab}' \
  "0 and -0 differ" \
  '{Corelib.Floats.PrimFloat.sub_$a2}({$float_0}, {$float_0}) != {Corelib.Floats.PrimFloat.opp_$a1}({$float_0})' \
  "an operation on a long string equals its value" \
  '{Corelib.Strings.PrimString.length_$a1}({Corelib.Strings.PrimString.make_$a2}({$int_1000}, {$int_97})) = {$int_1000}'
holds inst_ax.p '^_HAMMER_COQ_LITERAL_[0-9]+$' \
  "an operation whose value is a pair equals it" \
  '{Corelib.Numbers.Cyclic.Int63.PrimInt63.diveucl_$a2}({$int_7}, {$int_2}) = {N.pair_$a4}({Corelib.Numbers.Cyclic.Int63.PrimInt63.int}, {Corelib.Numbers.Cyclic.Int63.PrimInt63.int}, {$int_3}, {$int_1})' \
  "an operation on a variable equals its value at a literal" \
  '{Corelib.Numbers.Cyclic.Int63.PrimInt63.ltb_$a2}({$int_2}, {$int_7}) = {N.true} & {Corelib.Numbers.Cyclic.Int63.PrimInt63.ltb_$a2}({$int_7}, {$int_7}) = {N.false}'
holds rel_ax.p '^_HAMMER_COQ_LITERAL_[0-9]+$' \
  "an operation on two variables equals its value where a term matches" \
  '{Corelib.Numbers.Cyclic.Int63.PrimInt63.ltb_$a2}({$int_2}, {$int_3}) = {N.true} & {Corelib.Numbers.Cyclic.Int63.PrimInt63.ltb_$a2}({$int_4}, {$int_5}) = {N.true}'
lacks rel_ax.p "an operation on two variables is not evaluated at all literals" \
  'LITERAL.*ltb.*\(c_24int__5, *c_24int__2\)'
holds to_Z_ax.p '^_HAMMER_COQ_LITERAL_[0-9]+$' \
  "a definition below a predicate equals its value where a term matches" \
  '{Corelib.Numbers.Cyclic.Int63.Uint63Axioms.to_Z_$a1}({$int_3}) = {Corelib.Numbers.BinNums.Zpos_$a1}({Corelib.Numbers.BinNums.xI_$a1}({Corelib.Numbers.BinNums.xH}))'
has to_Z_ax.p "a predicate that holds at the values is stated" 'LITERAL_[0-9]+., axiom, \(*[A-Za-z0-9_]*lt___24a2'
has false_ax.p "a predicate that fails at the values is denied" 'LITERAL_[0-9]+., axiom, \(*~ *\(*[A-Za-z0-9_]*lt___24a2'
lacks false_ax.p "a predicate at an unknown value is left alone" 'LITERAL.*unknown'
has either_ax.p "a disjunction with an unknown case that holds is stated" 'LITERAL_[0-9]+., axiom, \(*[A-Za-z0-9_]*either___24a2'
lacks same_ax.p "different proofs and functions are not said to differ" 'LITERAL.*same__'
holds def_ax.p '^_HAMMER_COQ_LITERAL_[0-9]+$' \
  "a definition on integers equals its value" \
  '{M.digits_$a1}({$int_4}) = {N.cons_$a3}({Corelib.Numbers.Cyclic.Int63.PrimInt63.int}, {$int_5}, {N.nil_$a1}({Corelib.Numbers.Cyclic.Int63.PrimInt63.int}))' \
  "a constant defined as a literal equals it" '{M.max} = {$int_16777211}'
lacks def_ax.p "a stuck term and a long evaluation have no value" \
  'LITERAL.*(stuck|power)'
lacks cat_ax.p "long values are not all written" 'c_24string__(ab){200}'
lacks record_ax.p "a record with an erased proof is not evaluated" \
  'LITERAL.*(hi|mk_*range)___24a'
lacks subset_ax.p "an element of a subset is not evaluated" 'LITERAL.*root'
lacks subset_record_ax.p "an element of a subset record is not evaluated" 'LITERAL.*first'
lacks proof_ax.p "a function with an erased proof is not evaluated" 'LITERAL.*pick'
has cfg_ax.p "a record with a constructor term as a parameter is evaluated" 'LITERAL.*width.* = c_24int__5\)'
has cfg_ax.p "a parameter that no type depends on may be a variable" 'LITERAL.*height.* = c_24int__6\)'
has cfg_ax.p "a field whose type depends on the parameter is plain data" 'LITERAL.*size.* = c_24int__6\)'
lacks opt_ax.p "a parameter that a type depends on may not be an operation or a variable" 'LITERAL.*size'
has box_ax.p "a variable for a type gets a value with the others" 'LITERAL.*diff___24a2\([A-Za-z0-9_]*nat,'
has part_ax.p "a record is evaluated where its parameter leaves nothing out" 'LITERAL.*top.*false.* = c_24int__3\)'
lacks part_ax.p "a record is not evaluated where its parameter leaves a proof out" 'LITERAL.*top.*true'
lacks part_ax.p "a variable for a proposition gets no value" 'LITERAL.*diff'
lacks neg_ax.p "a record is not evaluated where its parameter has another value" 'LITERAL.*top'
lacks proof_box_ax.p "nor does one without a guard" 'LITERAL.*diff'
lacks name_ax.p "a variable gets no value from another one with its name" 'LITERAL.*total'
has guess.p "a predicate in a hypothesis is evaluated at a guess, beside a lemma with ever new uses" \
  'LITERAL_[0-9]+., axiom, \(*[A-Za-z0-9_]*lt___24a2.*xO.*xI'
# A family with its indices in the definition of its arity.
has d_len.out "a match on a family with hidden indices has its equations" \
  '^\$_def_%Mlen\$star_step: '
# Existential variables; E is a binary predicate, and n a hypothesis.
E='E___24a2'
value='conjecture, !\[(V[^]]*)\]:\([^ ]*nat___24t\(\1\) => '
has evar_hyp.p "a hypothesis with an evar is a premise under its quantifier" \
  "$value\\?\\[(V[^]]*)\\]:\\(.*$E\\(cn,\\2\\) => .*$E\\(\\2,\\2\\)"
has evar_product.p "an evar is quantified inside a product its context has" \
  "$value.*\\?\\[(V[^]]*)\\]:\\(.*$E\\(\\1,\\2\\)"
has evar_function.p "an evar at two values of n is a function of n" \
  "\\?\\[(V[^]]*)\\]:\\(.*$E\\(cn,happ\\(\\1,cn\\)\\) => .*$E\\(([^ ]*),happ\\(\\1,\\2\\)\\)"
constant="conjecture, .*!\\[(V[^]]*)\\]:\\([^!]*\\?\\[(V[^]]*)\\]:\\(.*!\\[(V[^]]*)\\]:\\([^ ]* => \\(?happ\\(\\2,\\3\\) = \\1\\)"
has evar_function.p "an evar that becomes a function may be constant" "$constant"
lacks evar_own_function.p "only an evar that becomes a function gets constant functions" "$constant"
has evar_type.p "an evar is quantified before one whose type mentions it, which may have no value" \
  "$value\\?\\[(V[^]]*)\\]:\\([^ ]* & \\?\\[(V[^]]*)\\]:\\([^ ]*vec___24t\\([^ ]*,\\2,\\3\\)"
has evar_proof.p "a proof evar is assumed" "conjecture, \\((p\\()?[^ ]*lt[^ ]*,cn\\)+ => .*$E\\("
has evar_instance.p "a proof evar at another evar is not assumed" \
  "$value\\?\\[(V[^]]*)\\]:\\([^ ]* & \\((p\\()?[^ ]*lt[^ ]*,\\2\\)+ & .*$E\\("
# A family whose arity is a definition outside the known ones.
has sj.p "a family with a defined arity translates" "^fof\\('_HAMMER_GOAL', conjecture,"
# A type that reaches itself through the variable of a let: the guard of the
# conjecture is its membership atom, whose definition is recursive.
has lt.p "the guard at a let-recursive type is its membership atom" \
  "^fof\\('_HAMMER_GOAL', conjecture, !\\[[^]]*\\]:\\(cspec__transl_2eLt___24t\\("
has lt.p "the membership definition of a let-recursive type is recursive" \
  "^fof\\('\\\$_member_[^']*', axiom, !\\[[^]]*\\]:\\(cspec__transl_2eLt___24t\\([^)]*\\) <=> .*cspec__transl_2eLt___24t\\("
holds lt.p '^\$_member_' "the membership definition of a let-recursive type" \
  '![X]: ({M.Lt_$t}(X) <=> (X = {M.lt0} | (X = {M.lt1} & ?[Y]: {M.Lt_$t}(Y))))'
# A family that meets itself at a growing parameter: the typing of gr is the
# membership atom of Grow 0, whose definition speaks of Grow 1.
has gr.p "the membership definition of Grow 0 speaks of Grow 1" \
  "^fof\\('\\\$_member_[^']*', axiom, !\\[[^]]*\\]:\\(cspec__transl_2eGrow___24t\\(cCorelib_2eInit_2eDatatypes_2eO,[^)]*\\) <=> .*cspec__transl_2eGrow___24t\\(cCorelib_2eInit_2eDatatypes_2eS___24a1\\(cCorelib_2eInit_2eDatatypes_2eO\\),"
holds gr.p '^\$_(typeof_spec_transl\.gr$|member_)' \
  "the typing at an instance of a growing family" '{M.Grow_$t}({N.O}, {M.gr})' \
  "the membership definition of an instance of a growing family" \
  '![X]: ({M.Grow_$t}({N.O}, X) <=> (X = {M.grow0_$a1}({N.O}) | (X = {M.grow1_$a1}({N.O}) & ?[Y]: {M.Grow_$t}({N.S_$a1}({N.O}), Y))))'
# The definition of an instance states the definition of the enumeration its
# payload mentions.
holds wr_nat.p '^\$_member_' "the membership definition of an instance" \
  '![X]: ({M.Wr_$t}({N.nat}, X) <=> (X = {M.wr0_$a1}({N.nat}) | (X = {M.wr1_$a1}({N.nat}) & ?[Y]: {M.codes_$t}(Y))))' \
  "the membership definition of the enumeration in its payload" "$codes_def"
# ClosureGuards: the proof in the equation of kx_n at kx1 is guarded by its
# proposition, an existential.
has closure_kx_n.p "the proof in an equation is guarded by its proposition" \
  "^fof\\('\\\$_def_%Mkx_n\\\$kx1', axiom, .*\\]:\\(\\?\\["
# The lift of nat -> Hf, built in the definition of Hf, states the atom of
# Hf, so the definition comes with the lift where it is reused; and the
# guard of sc_ax and the definition of Sc, whose carrier guard has that lift,
# are stated the same way whether or not the lift was built before.
holds sc_after.p '^\$_member_' "the definition of a type comes with its reused lift" \
  '![X]: ({M.Hf_$t}(X) <=> (X = {M.hf0} | X = {M.hf1} | X = {M.hf2} | X = {M.hf3} | X = {M.hf4} | X = {M.hf5} | X = {M.hf6} | X = {M.hf7} | (X = {M.hf8} & ?[Y]: {$_arrow_$t}({N.nat}, {M.Hf}, Y))))'
same "the guard of sc_ax does not depend on the lifts built before" \
  "cspec__transl_2eSc___24t(" sc_fresh.p sc_after.p
exit $status
