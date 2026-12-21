#!/usr/bin/env bash
set -euo pipefail

out=${1:-extraction_transl.out}
# The problems extraction_transl.v dumps; see transl-meaning-lib.sh.
dump_dir=${2:-}
assert_context=extraction_transl
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-assert-lib.sh"
# shellcheck source=tests/plugin/transl-meaning-lib.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)/transl-meaning-lib.sh"

# These assertions match an extended regular expression anywhere in a line; the
# require_line/forbid_line of the shared library match a literal line prefix.

# At least one output line matches the given pattern.
require_pattern() {
  local label=$1
  local pattern=$2
  grep -Eq -- "$pattern" "$out" || fail "$label (missing pattern: $pattern)"
}

# No output line matches the given pattern.
forbid_pattern() {
  local label=$1
  local pattern=$2
  if grep -Eq -- "$pattern" "$out"; then
    fail "$label (forbidden pattern present: $pattern)"
  fi
}

require_count_at_least() {
  local label=$1
  local pattern=$2
  local min=$3
  local count
  count=$(grep -Ec -- "$pattern" "$out" || true)
  if [ "$count" -lt "$min" ]; then
    fail "$label (expected >= $min matches for: $pattern; found $count)"
  fi
}

require_count_exact() {
  local label=$1
  local pattern=$2
  local expected=$3
  local count
  count=$(grep -Ec -- "$pattern" "$out" || true)
  if [ "$count" -ne "$expected" ]; then
    fail "$label (expected $expected matches for: $pattern; found $count)"
  fi
}




# The single membership definition that holds the given literal text, which
# the output repeats for each declaration whose axioms include it.
get_membership_definition() {
  local label=$1
  local needle=$2
  local lines
  mapfile -t lines < <(lines_with_prefix '$_member_' | grep -F -- "$needle" | sort -u || true)
  if [ "${#lines[@]}" -ne 1 ]; then
    fail "$label (expected one membership definition holding: $needle; found ${#lines[@]})"
  fi
  printf '%s\n' "${lines[0]}"
}

extract_unique_symbol() {
  local label=$1
  local text=$2
  local context_pattern=$3
  local symbol_pattern=$4
  local symbols
  mapfile -t symbols < <(
    printf '%s\n' "$text" |
      grep -Eo -- "$context_pattern" |
      grep -Eo -- "$symbol_pattern" |
      sort -u || true
  )
  if [ "${#symbols[@]}" -ne 1 ]; then
    fail "$label (expected one generated symbol; found ${#symbols[@]})"
  fi
  printf '%s\n' "${symbols[0]}"
}


# Proposition helpers are generated with fresh IDs.  Parse their binders and
# compare the complete defining equivalence instead of baking those IDs into a
# regular expression.
assert_binary_prop_is_equality() {
  local label=$1
  local symbol=$2
  local line
  local binders
  local lhs rhs expected
  line=$(get_unique_line "$label helper definition" "$symbol:")
  parse_binders "$label helper definition" "$line" universal 2 binders
  lhs=${binders[0]}
  rhs=${binders[1]}
  expected="$symbol: ![$lhs : \$Any]: (![$rhs : \$Any]: (((<=> @ (($symbol @ $lhs) @ $rhs)) @ ($lhs = $rhs))))"
  if [ "$line" != "$expected" ]; then
    fail "$label helper $symbol does not define its exact proposition as equality"
  fi
}

# The names of the definition axioms of a constant, sorted and joined by
# spaces: its one equation, or its split and linking equations.
def_names() {
  local name="\$_def_$1"
  lines_with_prefix "$name" | cut -d: -f1 |
    awk -v name="$name" '$0 == name || index($0, name "$") == 1' |
    LC_ALL=C sort -u | paste -sd' ' -
}

# A constant is defined by exactly the given axioms, named by their suffixes.
require_def_names() {
  local label=$1 constant=$2 actual expected
  shift 2
  expected=$(printf "\$_def_$constant%s\n" "$@" | LC_ALL=C sort | paste -sd' ' -)
  actual=$(def_names "$constant")
  [ "$actual" = "$expected" ] || fail "$label (definition axioms: $actual; expected: $expected)"
}

# Whether some output line beginning with PREFIX contains TEXT once its fresh
# names are canonical.
canon_text_present() {
  local lines
  lines=$(lines_with_prefix "$1" | canon_lines)
  grep -Fq -- "$2" <<<"$lines"
}

require_canon_line() {
  local label=$1 prefix=$2 text=$3
  canon_text_present "$prefix" "$text" ||
    fail "$label (no line beginning with $prefix holds, up to fresh names: $text)"
}

forbid_canon_line() {
  local label=$1 prefix=$2 text=$3
  if canon_text_present "$prefix" "$text"; then
    fail "$label (a line beginning with $prefix holds, up to fresh names: $text)"
  fi
}

# The AXIOMS argument of entails selecting the axioms with the given names.
axioms_named() {
  local name re=
  for name in "$@"; do
    re="$re${re:+|}^\\\$_$(printf '%s' "$name" | sed 's/[.$]/\\&/g')\$"
  done
  printf '%s\n' "$re"
}

# The dumped problem of a declaration.
problem() {
  printf '%s/%s.p\n' "$dump_dir" "$1"
}

# TPTP spellings of the Rocq names the meaning checks share.
nat_type='{Corelib.Init.Datatypes.nat}'
is_nat='{Corelib.Init.Datatypes.nat_$t}'
zero='{Corelib.Init.Datatypes.O}'
succ='{Corelib.Init.Datatypes.S_$a1}'

# The unary numeral of a natural number.
numeral() {
  local n=$1 term=$zero
  while [ "$n" -gt 0 ]; do
    term="$succ($term)"
    n=$((n - 1))
  done
  printf '%s\n' "$term"
}

# -----------------------------------------------------------------------------
# Global sanity checks enforced now.
# -----------------------------------------------------------------------------

forbid_pattern "Hammer_transl lookup failures" '^Error: Not found:'

# Same intent as transl.v's Init.Logic sanity check, but restricted to logical
# connective constants: this corpus intentionally still exposes proof constants
# such as eq_refl/False_rect on fallback paths.
forbid_pattern "untranslated Init.Logic connectives" 'Init\.Logic\.(and|or|not|iff|ex|all)\b'


# Proof arguments are proof-irrelevant: generated structural and definitional
# axioms must not leave tautological $Proof = $Proof equalities behind.
forbid_pattern "injectivity axioms omit proof-only equalities" '^\$_inj_.*\$Proof = \$Proof'
forbid_pattern "definition axioms omit proof-only equalities" '^\$_def_.*\$Proof = \$Proof'

# Shallowness gates for definitional output: split equations should not
# reintroduce type guards, existential packages, or disjunctive case bodies on
# definition lines.
forbid_pattern "definition axioms are HasType-free" '^\$_def_.*\$HasType'
forbid_pattern "definition axioms are existential-free" '^\$_def_.*\?\['
forbid_pattern "definition axioms are disjunction-free" '^\$_def_.*[|]'
forbid_pattern "default extraction output contains no opaque generic case symbol" '\$_generic_case_'

# -----------------------------------------------------------------------------
# Corpus constants: what their axioms state, in the problems
# extraction_transl.v dumps, and the form where the form is the point.
# -----------------------------------------------------------------------------

# SProp hypotheses are proof-like: the argument becomes a formula premise and is
# pruned from the term-level definition equation.  The unfolding is the applied
# typing axiom, beside the membership that states the constant inhabits its own
# type, as membership_transl.v pins for every product with erasable content.
# The type is a lifted name rather than an [$_arrow] application because an
# SProp domain is proof-like, and remove_type canonicalizes only informative
# domains.
sflag='{extraction_transl.sflag}'
sprop_arg_term='{extraction_transl.sprop_arg_term}'
require_canon_line "SProp argument's membership names a lifted type" \
  '$_typeof_extraction_transl.sprop_arg_term:' ' (($HasType @ extraction_transl.sprop_arg_term) @ $_type_1)'
entails "$(problem sprop_arg_term)" \
  "$(axioms_named typeof_extraction_transl.sprop_arg_term)|^\\\$_type_" \
  "SProp argument's membership takes the argument as a premise" \
  "p($sflag) => $is_nat($sprop_arg_term)"
not_entails "$(problem sprop_arg_term)" \
  "$(axioms_named typeof_extraction_transl.sprop_arg_term)|^\\\$_type_" \
  "SProp premise is kept in the membership" "$is_nat($sprop_arg_term)"
entails "$(problem sprop_arg_term)" \
  "$(axioms_named 'typeof_extraction_transl.sprop_arg_term$applied' def_extraction_transl.sprop_arg_term)" \
  "SProp argument is a premise of the applied typing" "p($sflag) => $is_nat($sprop_arg_term)" \
  "SProp proof argument is pruned from the definition" "$sprop_arg_term = {extraction_transl.sprop_consumer}"
not_entails "$(problem sprop_arg_term)" \
  "$(axioms_named 'typeof_extraction_transl.sprop_arg_term$applied')" \
  "SProp premise is kept in the applied typing" "$is_nat($sprop_arg_term)"

# A Prop premise must leave the extracted term unapplied across the implication
# (proof argument pruned from arity); its subset result is a membership.
spec_pruned='{extraction_transl.spec_pruned_$a1}'
require_canon_line "spec_pruned typing keeps its proof premise" \
  '$_typeof_extraction_transl.spec_pruned$applied:' '((=> @ (var_0_n_1 = var_0_n_1)) @ (($HasType @ (extraction_transl.spec_pruned @ var_0_n_1))'
forbid_pattern "spec_pruned proof premise must not be applied as a term" '^\$_typeof_extraction_transl\.spec_pruned(\$applied)?:.*extraction_transl\.spec_pruned @ .*\$Proof'
entails "$(problem spec_pruned)" \
  "$(axioms_named 'typeof_extraction_transl.spec_pruned$applied')|^\\\$_(member|lam)_" \
  "spec_pruned typing prunes the proof premise from its arity" \
  "![N]: ($is_nat(N) => ($is_nat($spec_pruned(N)) & N = $spec_pruned(N)))"

# User constants with proof/transport basenames must remain ordinary constants.
entails "$(problem ShadowTransport.eq_rect)" "$(axioms_named def_extraction_transl.ShadowTransport.eq_rect)" \
  "shadow eq_rect definition is not a fake transport definition" \
  "![A,B,C,D,E]: {extraction_transl.ShadowTransport.eq_rect_\$a5}(A,B,C,D,E) = E"
entails "$(problem shadow_eq_rect_user)" "$(axioms_named def_extraction_transl.shadow_eq_rect_user)" \
  "shadow eq_rect applications are not transport-erased" \
  "![A,B,C,D,E]: {extraction_transl.shadow_eq_rect_user_\$a5}(A,B,C,D,E) = {extraction_transl.ShadowTransport.eq_rect_\$a5}(A,B,C,D,E)"
entails "$(problem shadow_false_rect_user)" \
  "$(axioms_named def_extraction_transl.shadow_false_rect_user)|^\\\$_lam_" \
  "shadow False_rect type argument is not proof-erased" \
  "![P]: {extraction_transl.shadow_false_rect_user_\$a1}(P) = {extraction_transl.ShadowProofNames.False_rect_\$a2}({Corelib.Init.Specif.sig_\$a2}($nat_type,{\$_lam_1_\$a1}(P)),P)" \
  "shadow False_rect type argument keeps its predicate" "![P,M]: ({\$_lam_1_\$a2}(P,M) <=> P = M)"
entails "$(problem shadow_eq_refl_user)" "$(axioms_named def_extraction_transl.shadow_eq_refl_user)" \
  "shadow eq_refl application remains a term" \
  "{extraction_transl.shadow_eq_refl_user} = {extraction_transl.ShadowProofNames.eq_refl_\$a2}($nat_type,$zero)"
entails "$(problem shadow_eq_trans_user)" "$(axioms_named def_extraction_transl.shadow_eq_trans_user)" \
  "shadow eq_trans application remains a term" \
  "{extraction_transl.shadow_eq_trans_user} = {extraction_transl.ShadowProofNames.eq_trans_\$a6}($nat_type,$zero,$(numeral 1),$(numeral 2),$(numeral 11),$(numeral 12))"
entails "$(problem shadow_eq_sym_user)" "$(axioms_named def_extraction_transl.shadow_eq_sym_user)" \
  "shadow eq_sym application remains a term" \
  "{extraction_transl.shadow_eq_sym_user} = {extraction_transl.ShadowProofNames.eq_sym_\$a4}($nat_type,$zero,$(numeral 1),$(numeral 13))"
entails "$(problem shadow_jmeq_refl_user)" "$(axioms_named def_extraction_transl.shadow_jmeq_refl_user)" \
  "shadow JMeq_refl application remains a term" \
  "{extraction_transl.shadow_jmeq_refl_user} = {extraction_transl.ShadowProofNames.JMeq_refl_\$a2}($nat_type,$zero)"

# Split-case constructor binders are refreshed when they collide with function
# binders, so the function argument and constructor payload remain distinct.
entails "$(problem box_arg_collision)" '^\$_def_' \
  "box_arg_collision split keeps outer and constructor a distinct" \
  "![A,B,X]: {extraction_transl.box_arg_collision_\$a3}(A,B,{extraction_transl.onebox_intro_\$a2}(A,X)) = X"

# A user inductive whose field has type [F x] is instance-dependent: for
# [F : nat -> Prop], the field is proof-only even though the declaration-level
# formal [F : A -> Type] is not.  The definition unboxes the carrier and the
# occurrence guard is the membership atom of the package, whose definition is
# the carrier guard plus the predicate payload.
depbox_project='{extraction_transl.depbox_project_$a2}'
in_depbox='{extraction_transl.depbox_$t}'
is_nat_pred="{\$_arrow_\$t}($nat_type,{Prop},P)"
entails "$(problem depbox_project)" "$(axioms_named 'typeof_extraction_transl.depbox_project$applied')" \
  "depbox_project typing guards its argument by the membership of the package" \
  "![P,B]: (($is_nat_pred & $in_depbox($nat_type,P,B)) => $is_nat($depbox_project(P,B)))"
not_entails "$(problem depbox_project)" "$(axioms_named 'typeof_extraction_transl.depbox_project$applied')" \
  "depbox_project typing keeps the guard of its argument" \
  "![P,B]: ($is_nat_pred => $is_nat($depbox_project(P,B)))"
entails "$(problem depbox_project)" "$(axioms_named def_extraction_transl.depbox_project)|^\\\$_member_" \
  "depbox_project unboxes an instance-dependent user subset" "![P,B]: $depbox_project(P,B) = B" \
  "depbox membership is the carrier guard plus the predicate payload" \
  "![P,B]: ($is_nat_pred => ($in_depbox($nat_type,P,B) <=> ($is_nat(B) & p(happ(P,B)))))"

# A mutually recursive pair of apparent refinement carriers is not collapsible.
# Translation must terminate and retain its ordinary nominal guard, stated by
# the typing of the constant.
mutual_ref_identity='{extraction_transl.mutual_ref_identity_$a1}'
entails "$(problem mutual_ref_identity)" '^\$_def_' \
  "mutual refinement carrier cycle translation terminates" "![A]: $mutual_ref_identity(A) = A"
entails "$(problem mutual_ref_identity)" "$(axioms_named typeof_extraction_transl.mutual_ref_identity)|^\\\$_arrow_" \
  "mutual refinement carrier cycle falls back to a nominal guard" \
  "![A]: ({extraction_transl.mutual_ref_a_\$t}(A) => {extraction_transl.mutual_ref_a_\$t}($mutual_ref_identity(A)))"
not_entails "$(problem mutual_ref_identity)" "$(axioms_named typeof_extraction_transl.mutual_ref_identity)|^\\\$_arrow_" \
  "mutual refinement carrier guard is kept" "![A]: {extraction_transl.mutual_ref_a_\$t}($mutual_ref_identity(A))"

# [poly_ref A] changes classification when [A] is instantiated by a Prop, so
# formal-instance subset classification must not suppress declaration structure.
# Its constructor is erased, so its injectivity relates only the carriers.
require_line "parameter-dependent refinement keeps constructor injectivity" '$_inj_extraction_transl.poly_ref_intro:'
not_entails "$(problem poly_ref)" "$(axioms_named inj_extraction_transl.poly_ref_intro)" \
  "erased constructor injectivity does not infer parameter equality" "![A,B]: A = B"
forbid_canon_line "erased constructor injectivity states no parameter equality" \
  '$_inj_extraction_transl.poly_ref_intro:' 'var_0_A_1 = var_0_A_2'
entails "$(problem poly_ref)" "$(axioms_named inversion_extraction_transl.poly_ref)" \
  "parameter-dependent refinement keeps inversion" \
  "![A,X]: ({extraction_transl.poly_ref_\$t}(A,X) => t(X,A))"

# Split equations: variable-scrutinee definitions are emitted as one guard-free
# unit equation per constructor.
myadd='{extraction_matches.myadd_$a2}'
require_def_names "myadd splits on its scrutinee" extraction_matches.myadd '$O' '$S'
forbid_pattern "myadd split equations are guard/existential/disjunction free" '^\$_def_extraction_matches\.myadd[$].*(\$HasType|\?\[|[|])'
entails "$(problem myadd)" '^\$_def_' \
  "myadd zero split equation" "![M]: $myadd($zero,M) = M" \
  "myadd successor split equation" "![N,M]: $myadd($succ(N),M) = $succ($myadd(N,M))"
not_entails "$(problem myadd)" '^\$_def_' \
  "myadd zero equation is restricted to zero" "![N,M]: $myadd(N,M) = M"

fn_g='{extraction_matches.g_$a1}'
require_def_names "g splits on its nested scrutinees" extraction_matches.g '$O' '$S$O' '$S$S'
entails "$(problem g)" '^\$_def_' \
  "g zero split equation" "$fn_g($zero) = $zero" \
  "g one split equation" "$fn_g($(numeral 1)) = $(numeral 1)" \
  "g deep split equation" "![X]: $fn_g($succ($succ(X))) = X"

# k: compound scrutinee compilation emits one linking equation to a shared
# bool case symbol plus one unit equation per constructor for that symbol.
bool_case='{$_case_Corelib.Init.Datatypes.bool$1_$a1}'
require_def_names "k has a linking definition axiom" extraction_matches.k '$link'
forbid_pattern "k aux case equations are unit/guard-free" '^\$_case_Corelib\.Init\.Datatypes\.bool\$[^:]*:.*(\$HasType|\?\[|[|])'
entails "$(problem k)" '^\$_(def|case)_' \
  "k links to the bool case of its scrutinee" \
  "![B]: {extraction_matches.k_\$a1}(B) = $bool_case({Corelib.Init.Datatypes.negb_\$a1}(B))" \
  "k aux case true equation" "$bool_case({Corelib.Init.Datatypes.true}) = $zero" \
  "k aux case false equation" "$bool_case({Corelib.Init.Datatypes.false}) = $(numeral 1)"

# Mutual fixpoints: translating either body emits two equations for the result
# name, whose successor equation names the sibling by its constant, and no
# fresh symbol for the sibling.
even='{extraction_matches.even_$a1}'
odd='{extraction_matches.odd_$a1}'
require_def_names "even splits on its argument" extraction_matches.even '$O' '$S'
require_def_names "odd splits on its argument" extraction_matches.odd '$O' '$S'
forbid_pattern "mutual fixpoint translation emits no fresh symbol for the sibling" '^\$_fix_[^:]*_(even|odd)\$'
entails "$(problem even)" '^\$_def_' \
  "even zero equation" "$even($zero) = {Corelib.Init.Datatypes.true}" \
  "even successor equation names odd" "![N]: $even($succ(N)) = $odd(N)"
entails "$(problem odd)" '^\$_def_' \
  "odd zero equation" "$odd($zero) = {Corelib.Init.Datatypes.false}" \
  "odd successor equation names even" "![N]: $odd($succ(N)) = $even(N)"

# A subset constructor with a proof binder before the carrier must still erase
# the constructor occurrence in the type axiom guard: the typing states the
# membership of the erased carrier, whose definition states the payload.
proof_first_make='{extraction_transl.proof_first_make_$a1}'
forbid_pattern "proof-first subset type axiom must not keep the constructor application" '^\$_typeof_extraction_transl\.proof_first_make(\$applied)?:.*extraction_transl\.proof_first_intro'
forbid_pattern "proof-first subset definition must erase proof payloads" '^\$_def_extraction_transl\.proof_first_make:.*(Corelib\.Init\.Logic\.(I|eq_refl)|extraction_transl\.proof_first_intro)'
entails "$(problem proof_first_make)" \
  "$(axioms_named 'typeof_extraction_transl.proof_first_make$applied')|^\\\$_(member|lam)_" \
  "proof-first subset typing states the payload on the erased carrier" \
  "![N]: ($is_nat(N) => ($is_nat($proof_first_make(N)) & N = $proof_first_make(N)))"

# The h example has exactly three axioms: a carrier-only program equation, its
# membership, and a specification axiom, its applied typing, with nat guards
# and the membership atom of the subset.
fn_h='{extraction_deptypes.h_$a3}'
h_spec_axioms="$(axioms_named 'typeof_extraction_deptypes.h$applied')|^\\\$_(member|lam)_"
require_count_exact "h emits exactly its definition, typing and applied typing axioms" '^\$_(def|typeof)_extraction_deptypes\.h(\$applied)?:' 3
forbid_pattern "h output must not mention erased exist/proj1_sig" '^.*extraction_deptypes\.h.*Corelib\.Init\.Specif\.(exist|proj1_sig)'
entails "$(problem h)" "$(axioms_named def_extraction_deptypes.h)" \
  "h has the carrier-only definition equation" "![X,Y,Z]: $fn_h(X,Y,Z) = Z"
entails "$(problem h)" "$h_spec_axioms" \
  "h has the specification-extracted typing" \
  "![X,Y,Z]: (($is_nat(X) & $is_nat(Y) & $is_nat(Z) & X = Y & Y = Z) => ($is_nat($fn_h(X,Y,Z)) & X = $fn_h(X,Y,Z)))"
not_entails "$(problem h)" "$h_spec_axioms" \
  "h's specification rests on its premise y = z" "![X,Y,Z]: (($is_nat(X) & $is_nat(Y) & $is_nat(Z) & X = Y) => X = $fn_h(X,Y,Z))" \
  "h's specification rests on its premise x = y" "![X,Y,Z]: (($is_nat(X) & $is_nat(Y) & $is_nat(Z) & Y = Z) => X = $fn_h(X,Y,Z))" \
  "h's typing guards its arguments by nat" "![X,Y,Z]: ((X = Y & Y = Z) => $is_nat($fn_h(X,Y,Z)))"

# safe_pred: the dependent match still splits on nat and now keeps a definition
# for both branches while proof payloads in the live successor branch are erased.
safe_pred='{extraction_deptypes.safe_pred_$a1}'
require_def_names "safe_pred has split definition axioms" extraction_deptypes.safe_pred '$O' '$S'
forbid_pattern "safe_pred zero branch must not leak the erased sig package" '^\$_def_extraction_deptypes\.safe_pred[$]O:.*Corelib\.Init\.Specif\.sig'
entails "$(problem safe_pred)" '^\$_def_' \
  "safe_pred zero branch remains dead-code fallback" \
  "?[T]: $safe_pred($zero) = {Corelib.Init.Logic.False_rect_\$a1}(T)" \
  "safe_pred successor branch unboxes the subset result" "![M]: $safe_pred($succ(M)) = M"
entails "$(problem safe_pred)" \
  "$(axioms_named 'typeof_extraction_deptypes.safe_pred$applied')|^\\\$_(member|lam)_" \
  "safe_pred type axiom states the membership of the subset" \
  "![N]: (($is_nat(N) & N != $zero) => ($is_nat($safe_pred(N)) & N = $succ($safe_pred(N))))"
not_entails "$(problem safe_pred)" \
  "$(axioms_named 'typeof_extraction_deptypes.safe_pred$applied')|^\\\$_(member|lam)_" \
  "safe_pred specification rests on its nonzero premise" "![N]: ($is_nat(N) => N = $succ($safe_pred(N)))"

# Transport erasure: eq_rect/eq_rec/eq_ind-style casts are identities in the
# proof-irrelevant erasure model.
entails "$(problem tr)" '^\$_def_' \
  "tr has an identity definition" "![P,A,B,X]: {extraction_deptypes.tr_\$a4}(P,A,B,X) = X"

# proj1_sig's own subset match collapses to the identity equation; no
# per-occurrence delta unfolding is needed for users because this is a perfect
# demodulator.
entails "$(problem proj1_sig)" '^\$_def_' \
  "proj1_sig has an identity definition" "![A,P,E]: {Corelib.Init.Specif.proj1_sig_\$a3}(A,P,E) = E"

# pval: non-primitive projection over a proof-carrying record is the identity
# after subset-match collapse; its argument guard is the membership atom of
# posnat.
pval='{extraction_deptypes.pval_$a1}'
entails "$(problem pval)" '^\$_def_' "pval has an identity definition" "![P]: $pval(P) = P"
entails "$(problem pval)" "$(axioms_named 'typeof_extraction_deptypes.pval$applied')" \
  "pval type axiom states the membership of posnat" \
  "![P]: ({extraction_deptypes.posnat_\$t}(P) => $is_nat($pval(P)))"
not_entails "$(problem pval)" "$(axioms_named 'typeof_extraction_deptypes.pval$applied')" \
  "pval typing keeps the guard of its argument" "![P]: $is_nat($pval(P))"

# beq: sumbool-driven definition links through an auxiliary case symbol for
# the compound Nat.eq_dec scrutinee, whose sumbool constructors select the
# result.  The bool result guard is its membership atom; the sumbool guard of
# Nat.eq_dec, at propositions lifted at each occurrence, has no definition and
# is expanded in place to constructor tags plus payload formulas.
beq='{extraction_deptypes.beq_$a2}'
nat_eq_dec='{Stdlib.Arith.PeanoNat.Nat.eq_dec_$a2}'
sumbool_case='{$_case_Corelib.Init.Specif.sumbool$1_$a3}'
left='{Corelib.Init.Specif.left_$a2}'
right='{Corelib.Init.Specif.right_$a2}'
require_def_names "beq has a linking definition axiom" extraction_deptypes.beq '$link'
entails "$(problem beq)" '^\$_(def|case|prop)_' \
  "beq links through a sumbool case of Nat.eq_dec" \
  "![N,M]: $beq(N,M) = $sumbool_case(N,M,$nat_eq_dec(N,M))" \
  "beq aux case is true on a proof of equality" \
  "![N,M]: ?[A,B]: ($sumbool_case(N,M,$left(A,B)) = {Corelib.Init.Datatypes.true} & (p(A) <=> N = M))" \
  "beq aux case is false on a proof of disequality" \
  "![N,M]: ?[A,B]: ($sumbool_case(N,M,$right(A,B)) = {Corelib.Init.Datatypes.false} & (p(B) <=> N != M))"
entails "$(problem beq)" "$(axioms_named 'typeof_extraction_deptypes.beq$applied')" \
  "beq type axiom states the membership of its bool result" \
  "![N,M]: (($is_nat(N) & $is_nat(M)) => {Corelib.Init.Datatypes.bool_\$t}($beq(N,M)))"
forbid_pattern "Nat.eq_dec type axiom must not keep a sumbool HasType atom" '^\$_typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eq_dec(\$applied)?:.*Corelib\.Init\.Specif\.sumbool'
entails "$(problem Nat.eq_dec)" "$(axioms_named 'typeof_Stdlib.Arith.PeanoNat.Nat.eq_dec$applied')" \
  "Nat.eq_dec type axiom tags equal arguments left" \
  "![N,M]: (($is_nat(N) & $is_nat(M) & N = M) => ?[A,B]: $nat_eq_dec(N,M) = $left(A,B))" \
  "Nat.eq_dec type axiom tags distinct arguments right" \
  "![N,M]: (($is_nat(N) & $is_nat(M) & N != M) => ?[A,B]: $nat_eq_dec(N,M) = $right(A,B))"
not_entails "$(problem Nat.eq_dec)" "$(axioms_named 'typeof_Stdlib.Arith.PeanoNat.Nat.eq_dec$applied')" \
  "Nat.eq_dec type axiom keeps both of its branches" "![N,M]: (($is_nat(N) & $is_nat(M)) => N = M)"

# between: sig2 is declaration-level subset-like and erases to its carrier while
# both payload propositions are stated in the membership definition of the
# package its type axiom names.
entails "$(problem between)" '^\$_def_' \
  "between has an unboxed definition axiom" "![N]: {extraction_deptypes.between_\$a1}(N) = N"
require_pattern "between type axiom states the membership of the sig2 package" '^\$_typeof_extraction_deptypes\.between\$applied:.*\(\$HasType @ \(extraction_deptypes\.between @ var_0_n_[0-9]+\)\) @ \(\(\(Corelib\.Init\.Specif\.sig2 @ Corelib\.Init\.Datatypes\.nat\) @ '
require_pattern "the sig2 package of between is defined by both payloads" '^\$_member_[0-9]+: .*Corelib\.Init\.Specif\.sig2 @ .*\(\(& @ \(\(Corelib\.Init\.Peano\.le @ ([^ )]+)\) @ ([^ )]+)\)\) @ \(\(Corelib\.Init\.Peano\.le @ \2\) @ \(Corelib\.Init\.Datatypes\.S @ \1\)\)\)'
forbid_pattern "between definition must not mention exist2" '^\$_def_extraction_deptypes\.between:.*Corelib\.Init\.Specif\.exist2'

# tag: prod-with-Prop is a per-instance subset; pair erases to the informative
# first component and the result guard carries the equality payload.
require_pattern "tag has an unboxed definition axiom" '^\$_def_extraction_deptypes\.tag:.*= 0_n\)'
require_pattern "tag type axiom expands the prod payload" '^\$_typeof_extraction_deptypes\.tag\$applied:.*\(& @ \(\(\$HasType @ \(extraction_deptypes\.tag @ var_0_n_[0-9]+\)\) @ Corelib\.Init\.Datatypes\.nat\)\) @ \(var_0_n_[0-9]+ = var_0_n_[0-9]+\)'
forbid_pattern "tag definition must not mention pair" '^\$_def_extraction_deptypes\.tag:.*Corelib\.Init\.Datatypes\.pair'
forbid_pattern "tag proof payload is erased" '^\$_def_extraction_deptypes\.tag:.*Corelib\.Init\.Logic\.eq_refl'
forbid_pattern "tag type axiom must not keep a prod HasType atom" '^\$_typeof_extraction_deptypes\.tag(\$applied)?:.*Corelib\.Init\.Datatypes\.prod'

# Indexed-family match: vhead is a normal split-pattern equation over Vector.t;
# it must not introduce existential case bodies in definition axioms.
require_pattern "vhead has a cons split equation" '^\$_def_extraction_deptypes\.vhead[$]cons:.*= var_1_h_[0-9]+\)'
forbid_pattern "vhead split equations are existential-free" '^\$_def_extraction_deptypes\.vhead[$].*\?\['

# Forded split equations do not depend on index premises recovered from a
# scrutinee's declared type.  dsize and dheight therefore emit both equations
# unconditionally even though their declared types are type-level functions.
dsize_leaf_line=$(get_unique_line "dsize leaf equation" '$_def_extraction_deptypes.dsize$dleaf:')
parse_binders "dsize leaf equation" "$dsize_leaf_line" universal 1 dsize_leaf_binders
dsize_outer=${dsize_leaf_binders[0]}
require_text_count_exact "dsize has an unconditional leaf equation" "$dsize_leaf_line" "(((extraction_deptypes.dsize @ $dsize_outer) @ extraction_deptypes.dleaf) = Corelib.Init.Datatypes.O)" 1

dsize_node_line=$(get_unique_line "dsize node equation" '$_def_extraction_deptypes.dsize$dnode:')
parse_binders "dsize node equation" "$dsize_node_line" universal 4 dsize_node_binders
dsize_outer=${dsize_node_binders[0]}
dsize_n=${dsize_node_binders[1]}
dsize_left=${dsize_node_binders[2]}
dsize_right=${dsize_node_binders[3]}
require_text_count_exact "dsize correlates its node binders with the result" "$dsize_node_line" "((extraction_deptypes.dsize @ $dsize_outer) @ (((extraction_deptypes.dnode @ $dsize_n) @ $dsize_left) @ $dsize_right)) = (Corelib.Init.Datatypes.S @ $dsize_n)" 1
forbid_pattern "dsize split equations have no legacy index premise" '^\$_def_extraction_deptypes\.dsize[$].*=> @'
forbid_pattern "dsize split equations do not expose the declared type-level function" '^\$_def_extraction_deptypes\.dsize[$].*extraction_deptypes\.(dres|dred|dblack|dpair)'

dheight_zero_line=$(get_unique_line "dheight zero equation" '$_def_extraction_deptypes.dheight$dbox_zero:')
parse_binders "dheight zero equation" "$dheight_zero_line" universal 1 dheight_zero_binders
dheight_outer=${dheight_zero_binders[0]}
require_text_count_exact "dheight has an unconditional zero equation" "$dheight_zero_line" "((extraction_deptypes.dheight @ $dheight_outer) @ (extraction_deptypes.dbox_zero @ extraction_deptypes.dred)) = Corelib.Init.Datatypes.O" 1

dheight_succ_line=$(get_unique_line "dheight successor equation" '$_def_extraction_deptypes.dheight$dbox_succ:')
parse_binders "dheight successor equation" "$dheight_succ_line" universal 3 dheight_succ_binders
dheight_outer=${dheight_succ_binders[0]}
dheight_n=${dheight_succ_binders[1]}
dheight_payload=${dheight_succ_binders[2]}
require_text_count_exact "dheight correlates its successor binders with the result" "$dheight_succ_line" "((extraction_deptypes.dheight @ $dheight_outer) @ (((extraction_deptypes.dbox_succ @ extraction_deptypes.dred) @ $dheight_n) @ $dheight_payload)) = (Corelib.Init.Datatypes.S @ $dheight_n)" 1
forbid_pattern "dheight split equations have no legacy index premise" '^\$_def_extraction_deptypes\.dheight[$].*=> @'
forbid_pattern "dheight split equations do not expose the declared type-level function" '^\$_def_extraction_deptypes\.dheight[$].*extraction_deptypes\.dswap'

# The same rule makes a match through a type-level fixpoint translatable: the
# head normalizer takes the fixpoint iota step, and fording no longer needs an
# index guard read from the declared type either way.
dstack_leaf_line=$(get_unique_line "dstack_size leaf equation" '$_def_extraction_deptypes.dstack_size$dleaf:')
parse_binders "dstack_size leaf equation" "$dstack_leaf_line" universal 1 dstack_leaf_binders
dstack_outer=${dstack_leaf_binders[0]}
require_text_count_exact "dstack_size has an unconditional leaf equation" "$dstack_leaf_line" "(((extraction_deptypes.dstack_size @ $dstack_outer) @ extraction_deptypes.dleaf) = Corelib.Init.Datatypes.O)" 1

dstack_node_line=$(get_unique_line "dstack_size node equation" '$_def_extraction_deptypes.dstack_size$dnode:')
parse_binders "dstack_size node equation" "$dstack_node_line" universal 4 dstack_node_binders
dstack_outer=${dstack_node_binders[0]}
dstack_n=${dstack_node_binders[1]}
dstack_left=${dstack_node_binders[2]}
dstack_right=${dstack_node_binders[3]}
require_text_count_exact "dstack_size correlates its node binders with the result" "$dstack_node_line" "((extraction_deptypes.dstack_size @ $dstack_outer) @ (((extraction_deptypes.dnode @ $dstack_n) @ $dstack_left) @ $dstack_right)) = (Corelib.Init.Datatypes.S @ $dstack_n)" 1
forbid_pattern "dstack_size split equations have no legacy index premise" '^\$_def_extraction_deptypes\.dstack_size[$].*=> @'
require_pattern "dstack_size retains its typing axiom" '^\$_typeof_extraction_deptypes\.dstack_size:'

# A guard leaf is classified at the occurrence type, so it needs the same
# fixpoint iota step.  A collapsed refinement emits no inversion axiom either,
# so a leaf that failed to recognize the family would state nothing at all about
# the value rather than merely stating less.
fstack_typeof_line=$(get_unique_line "fstack_value typing axiom" '$_typeof_extraction_deptypes.fstack_value:')
fstack_type_symbol=$(extract_unique_symbol "fstack_value typing helper" "$fstack_typeof_line" '\$_type_[0-9]+' '\$_type_[0-9]+')
fstack_type_line=$(get_unique_line "fstack_value typing helper definition" "$fstack_type_symbol:")
parse_binders "fstack_value typing helper" "$fstack_type_line" universal 3 fstack_type_binders
fstack_bound=${fstack_type_binders[1]}
fstack_carrier=${fstack_type_binders[2]}
fstack_lam=$(extract_unique_symbol "fstack_value refinement predicate" "$fstack_type_line" '\$_lam_[0-9]+' '\$_lam_[0-9]+')
require_text_count_exact "fstack_value states its refinement guard at the occurrence bound" "$fstack_type_line" "((\$HasType @ $fstack_carrier) @ ((Corelib.Init.Specif.sig @ Corelib.Init.Datatypes.nat) @ ($fstack_lam @ $fstack_bound)))" 1
fstack_member_line=$(get_membership_definition "fstack_value refinement definition" "@ ($fstack_lam @ ")
parse_binders "fstack_value refinement definition" "$fstack_member_line" universal 2 fstack_member_binders
require_text_count_exact "the refinement of fstack_value is defined by its carrier and bound" "$fstack_member_line" "((& @ ((\$HasType @ ${fstack_member_binders[1]}) @ Corelib.Init.Datatypes.nat)) @ ((Corelib.Init.Peano.lt @ ${fstack_member_binders[1]}) @ ${fstack_member_binders[0]}))" 1
forbid_text "fstack_value guard does not degrade to a nominal fixpoint-typed leaf" "$fstack_type_line" "extraction_deptypes.fstack @"

# The nested outer match is known to inspect [dtree 0].  Rigid-clash pruning
# retains its leaf equation and removes the impossible successor-indexed node
# equation.  The link also pins that the outer auxiliary receives exactly the
# result of the inner option case, not a surplus type-level-function argument.
require_pattern "the inner case supplies the outer scrutinee its unapplied type" '^\$_def_extraction_deptypes\.dnested[$]link:.*= \(\$_case_extraction_deptypes\.dtree[$][0-9]+ @ \(\$_case_Corelib\.Init\.Datatypes\.option[$][0-9]+ @ 0_o\)\)\)'
require_pattern "the outer case auxiliary keeps its leaf equation" '^\$_case_extraction_deptypes\.dtree[$][0-9]+[$]dleaf:'
forbid_pattern "rigid clash prunes the outer node equation" '^\$_case_extraction_deptypes\.dtree[$][0-9]+[$]dnode:'

# The compared indices are head-normalized where they are compared, not
# normalized in advance, so a computed index still exposes its constructor.
require_pattern "a computed index keeps the branch it admits" '^\$_def_extraction_deptypes\.dcomputed[$]dnode:'
forbid_pattern "a computed index prunes the branch it clashes with" '^\$_def_extraction_deptypes\.dcomputed[$]dleaf:'

# That normalization is budgeted.  An index whose head the budget does not
# reach is undecided, and an undecided comparison prunes nothing: both branches
# survive, which costs an impossible equation rather than a reachable one.
require_pattern "an index beyond the normalization budget keeps its leaf branch" '^\$_def_extraction_deptypes\.dcomputed_deep[$]dleaf:'
require_pattern "an index beyond the normalization budget keeps its node branch" '^\$_def_extraction_deptypes\.dcomputed_deep[$]dnode:'

# Indexed-family fixtures: solved constructor arguments and erased proof fields
# make the split equations unconditional, while occurrence guards retain the
# informative payload and residual index equations.  Generated binder suffixes
# are unstable, so parse each inversion line once and use fixed-text fragments
# that correlate the exact binders across guards, constructors, and equations.
breflect_line=$(get_unique_line "breflect inversion" '$_inversion_extraction_indexed.breflect:')
parse_binders "breflect inversion" "$breflect_line" universal 3 breflect_binders
breflect_p=${breflect_binders[0]}
breflect_index=${breflect_binders[1]}
breflect_value=${breflect_binders[2]}
breflect_index_guard="((| @ ($breflect_index = Corelib.Init.Datatypes.true)) @ ($breflect_index = Corelib.Init.Datatypes.false))"
require_text "breflect inversion begins with the membership atom of its subject" "$breflect_line" "![$breflect_value : \$Any]: (((=> @ ((\$HasType @ $breflect_value) @ ((extraction_indexed.breflect @ $breflect_p) @ $breflect_index))) @ "
forbid_text "breflect inversion does not type its proposition binder" "$breflect_line" "\$HasType @ $breflect_p) @ Prop"
forbid_text "breflect inversion does not guard its boolean index" "$breflect_line" "$breflect_index_guard"
require_text_count_exact "breflect ReflectT reverse branch correlates constructor, payload, and index" "$breflect_line" "((& @ $breflect_p) @ ((& @ ($breflect_index = Corelib.Init.Datatypes.true)) @ ($breflect_value = (extraction_indexed.BReflectT @ $breflect_p))))" 1
require_text_count_exact "breflect ReflectF reverse branch correlates constructor, payload, and index" "$breflect_line" "((& @ (~ @ $breflect_p)) @ ((& @ ($breflect_index = Corelib.Init.Datatypes.false)) @ ($breflect_value = (extraction_indexed.BReflectF @ $breflect_p))))" 1
# The membership definition of breflect states the forward branches.
breflect_member_line=$(get_membership_definition "breflect membership definition" '(extraction_indexed.breflect @')
parse_binders "breflect membership definition" "$breflect_member_line" universal 3 breflect_binders
breflect_p=${breflect_binders[0]}
breflect_index=${breflect_binders[1]}
breflect_value=${breflect_binders[2]}
require_text_count_exact "breflect ReflectT forward branch correlates constructor, payload, and index" "$breflect_member_line" "((& @ ($breflect_value = (extraction_indexed.BReflectT @ $breflect_p))) @ ((& @ $breflect_p) @ ($breflect_index = Corelib.Init.Datatypes.true)))" 1
require_text_count_exact "breflect ReflectF forward branch correlates constructor, payload, and index" "$breflect_member_line" "((& @ ($breflect_value = (extraction_indexed.BReflectF @ $breflect_p))) @ ((& @ (~ @ $breflect_p)) @ ($breflect_index = Corelib.Init.Datatypes.false)))" 1

# The guard of the subject is its membership atom, and the index solves the
# argument of tg in its expansion, so the index keeps its guard, before that of
# the subject.  The
# field of tg is the index, solved: it has no witness, and the consequent
# states its guard and the constructor at the index.
tagged_line=$(get_unique_line "tagged inversion" '$_inversion_extraction_indexed.tagged:')
parse_binders "tagged inversion outer" "$tagged_line" universal 2 tagged_outer_binders
tagged_index=${tagged_outer_binders[0]}
tagged_value=${tagged_outer_binders[1]}
require_text "tagged inversion begins with the guards of its solved index and its subject" \
  "$tagged_line" \
  "![$tagged_value : \$Any]: (((=> @ ((\$HasType @ $tagged_index) @ "\
"Corelib.Init.Datatypes.nat)) @ ((=> @ ((\$HasType @ $tagged_value) @ "\
"(extraction_indexed.tagged @ $tagged_index))) @ "
parse_binders "tagged inversion constructor" "$tagged_line" existential 0 \
  tagged_constructor_binders
require_text_count_exact "tagged inversion states the field at its index" \
  "$tagged_line" \
  "@ ((& @ ((\$HasType @ $tagged_index) @ Corelib.Init.Datatypes.nat)) @ "\
"($tagged_value = (extraction_indexed.tg @ $tagged_index)))" 1

okp_line=$(get_unique_line "okp inversion" '$_inversion_extraction_indexed.okp:')
parse_binders "okp inversion" "$okp_line" universal 2 okp_binders
okp_n=${okp_binders[0]}
okp_index=${okp_binders[1]}
forbid_text "okp inversion does not type its parameter" "$okp_line" "\$HasType @ $okp_n) @ Corelib.Init.Datatypes.nat"
forbid_text "okp inversion does not type its result index" "$okp_line" "\$HasType @ $okp_index) @ Corelib.Init.Datatypes.nat"
require_text_count_exact "okp inversion correlates its family parameters and successor index" "$okp_line" "![$okp_index : \$Any]: (((=> @ ((extraction_indexed.okp @ $okp_n) @ $okp_index)) @ ($okp_index = (Corelib.Init.Datatypes.S @ $okp_n)))" 1

vec_line=$(get_unique_line "vec inversion" '$_inversion_extraction_indexed.vec:')
parse_binders "vec inversion outer" "$vec_line" universal 3 vec_outer_binders
parse_binders "vec inversion vcons" "$vec_line" existential 3 vec_constructor_binders
vec_a=${vec_outer_binders[0]}
vec_index=${vec_outer_binders[1]}
vec_value=${vec_outer_binders[2]}
vec_n=${vec_constructor_binders[0]}
vec_payload=${vec_constructor_binders[1]}
vec_tail=${vec_constructor_binders[2]}
require_text "vec inversion begins with the guard of its subject" "$vec_line" "![$vec_value : \$Any]: (((=> @ ((\$HasType @ $vec_value) @ ((extraction_indexed.vec @ $vec_a) @ $vec_index))) @ ((| @ "
forbid_text "vec inversion does not type its parameter" "$vec_line" "(\$HasType @ $vec_a) @ Type)"
forbid_text "vec inversion does not type its index" "$vec_line" "(\$HasType @ $vec_index) @ Corelib.Init.Datatypes.nat)"
require_text_count_exact "vec inversion correlates its vnil parameter and zero index" "$vec_line" "((& @ ($vec_index = Corelib.Init.Datatypes.O)) @ ($vec_value = (extraction_indexed.vnil @ $vec_a)))" 1
require_text "vec inversion types its vcons index" "$vec_line" "?[$vec_n : \$Any]: (((& @ ((\$HasType @ $vec_n) @ Corelib.Init.Datatypes.nat))"
require_text "vec inversion types its payload at the exact family parameter" "$vec_line" "?[$vec_payload : \$Any]: (((& @ ((\$HasType @ $vec_payload) @ $vec_a))"
require_text "vec inversion types its tail at the exact parameter and constructor index" "$vec_line" "?[$vec_tail : \$Any]: (((& @ ((\$HasType @ $vec_tail) @ ((extraction_indexed.vec @ $vec_a) @ $vec_n)))"
require_text_count_exact "vec inversion correlates its successor index and complete vcons payload" "$vec_line" "((& @ ($vec_index = (Corelib.Init.Datatypes.S @ $vec_n))) @ ($vec_value = ((((extraction_indexed.vcons @ $vec_a) @ $vec_n) @ $vec_payload) @ $vec_tail)))" 1

# The constructor argument a result index fords is not quantified again: it is
# the scrutinee's own index, so the branch equation binds it once.
untag_line=$(get_unique_line "untag constructor equation" '$_def_extraction_indexed.untag$tg:')
parse_binders "untag constructor equation" "$untag_line" universal 1 untag_binders
untag_index=${untag_binders[0]}
require_text_count_exact "untag fords its constructor index to the occurrence index" "$untag_line" "((extraction_indexed.untag @ $untag_index) @ (extraction_indexed.tg @ $untag_index)) = $untag_index)" 1
forbid_pattern "untag has no legacy index premise" '^\$_def_extraction_indexed\.untag[$]tg:.*=> @'

ibval_line=$(get_unique_line "ibval constructor equation" '$_def_extraction_indexed.ibval$IBounded:')
parse_binders "ibval constructor equation" "$ibval_line" universal 2 ibval_binders
ibval_outer=${ibval_binders[0]}
ibval_carrier=${ibval_binders[1]}
require_text_count_exact "ibval correlates its carrier argument with the result" "$ibval_line" "((extraction_indexed.ibval @ $ibval_outer) @ $ibval_carrier) = $ibval_carrier)" 1
forbid_pattern "ibval carrier equation is unconditional" '^\$_def_extraction_indexed\.ibval[$]IBounded:.*=> @'
forbid_pattern "ibval definition omits the erased subset constructor" '^\$_def_extraction_indexed\.ibval[$]IBounded:.*extraction_indexed\.IBounded'

# A body reading the solved index instead of the carrier must equate the result
# with the scrutinee's index.  A fresh binder there would occur only on the
# right-hand side, and the collapse of the constructor to its carrier would
# then make any two indices equal.
ibidx_line=$(get_unique_line "ibidx constructor equation" '$_def_extraction_indexed.ibidx$IBounded:')
parse_binders "ibidx constructor equation" "$ibidx_line" universal 2 ibidx_binders
ibidx_outer=${ibidx_binders[0]}
ibidx_carrier=${ibidx_binders[1]}
require_text_count_exact "ibidx fords its solved index to the scrutinee index" "$ibidx_line" "((extraction_indexed.ibidx @ $ibidx_outer) @ $ibidx_carrier) = $ibidx_outer)" 1
forbid_pattern "ibidx carrier equation is unconditional" '^\$_def_extraction_indexed\.ibidx[$]IBounded:.*=> @'
forbid_pattern "ibidx definition omits the erased subset constructor" '^\$_def_extraction_indexed\.ibidx[$]IBounded:.*extraction_indexed\.IBounded'

# The same body behind a type-level fixpoint.  The occurrence indices fording
# reads come from the scrutinee's declared type, so they depend on the fixpoint
# iota step of the head normalizer.
istack_line=$(get_unique_line "istack_index constructor equation" '$_def_extraction_indexed.istack_index$IBounded:')
parse_binders "istack_index constructor equation" "$istack_line" universal 2 istack_binders
istack_outer=${istack_binders[0]}
istack_carrier=${istack_binders[1]}
require_text_count_exact "istack_index fords its solved index to the scrutinee index" "$istack_line" "((extraction_indexed.istack_index @ $istack_outer) @ $istack_carrier) = $istack_outer)" 1

# Head normalization is budgeted, so a deep enough wrapper leaves the family
# unrecognized however far the normalizer is widened.  Nothing can be forded
# then, and the solved index would stay universally quantified while occurring
# only on the right-hand side of the branch equation -- which, once the
# constructor collapses to its carrier, equates every two indices.  The split
# equations are omitted instead, costing completeness rather than soundness.
forbid_pattern "an unrecognized indexed refinement emits no carrier-collapsed equation" '^\$_def_extraction_indexed\.istack_index_deep[$]'
require_pattern "an unrecognized indexed refinement keeps its typing axiom" '^\$_typeof_extraction_indexed\.istack_index_deep:'

ibval_typeof_line=$(get_unique_line "ibval typing axiom" '$_typeof_extraction_indexed.ibval$applied:')
parse_binders "ibval typing axiom" "$ibval_typeof_line" universal 2 ibval_typeof_binders
ibval_n=${ibval_typeof_binders[0]}
ibval_b=${ibval_typeof_binders[1]}
require_text "ibval typing axiom types its exact index binder" "$ibval_typeof_line" "((\$HasType @ $ibval_n) @ Corelib.Init.Datatypes.nat)"
require_text_count_exact "ibval typing axiom states its package by the membership atom at its bound" "$ibval_typeof_line" "((\$HasType @ $ibval_b) @ (extraction_indexed.ibounded @ $ibval_n))" 1
require_text_count_exact "ibval typing axiom correlates its result application" "$ibval_typeof_line" "((\$HasType @ ((extraction_indexed.ibval @ $ibval_n) @ $ibval_b)) @ Corelib.Init.Datatypes.nat)" 1
ibounded_member_line=$(get_membership_definition "ibounded membership definition" '(extraction_indexed.ibounded @')
parse_binders "ibounded membership definition" "$ibounded_member_line" universal 2 ibounded_member_binders
require_text_count_exact "ibounded is defined by its carrier and bound" "$ibounded_member_line" "((& @ ((\$HasType @ ${ibounded_member_binders[1]}) @ Corelib.Init.Datatypes.nat)) @ ((Corelib.Init.Peano.lt @ ${ibounded_member_binders[1]}) @ ${ibounded_member_binders[0]}))" 1

ibounded_typeof_line=$(get_unique_line "indexed subset typing axiom" '$_typeof_extraction_indexed.ibounded:')
ibounded_applied_line=$(get_unique_line "indexed subset applied typing axiom" '$_typeof_extraction_indexed.ibounded$applied:')
parse_binders "indexed subset applied typing axiom" "$ibounded_applied_line" universal 1 ibounded_applied_binders
ibounded_n=${ibounded_applied_binders[0]}
[ "$ibounded_applied_line" = "\$_typeof_extraction_indexed.ibounded\$applied: ![$ibounded_n : \$Any]: (((=> @ ((\$HasType @ $ibounded_n) @ Corelib.Init.Datatypes.nat)) @ ((\$HasType @ (extraction_indexed.ibounded @ $ibounded_n)) @ Type)))" ] || fail "indexed subset declaration has the wrong applied typing axiom"
[ "$ibounded_typeof_line" = '$_typeof_extraction_indexed.ibounded: (($HasType @ extraction_indexed.ibounded) @ (($_arrow @ Corelib.Init.Datatypes.nat) @ Type))' ] || fail "indexed subset declaration has the wrong ordinary type axiom"
forbid_pattern "indexed subset constructor injectivity is skipped by default" '^\$_inj_extraction_indexed\.IBounded:'
forbid_pattern "indexed subset inversion is skipped by default" '^\$_inversion_extraction_indexed\.ibounded:'

# An under-applied constructor of an indexed subset is eta-expanded and then
# collapsed to its carrier.  The residual fields are typed through the argument
# the result index fords, so their payload must be instantiated at the
# occurrence's own index rather than at the index formal the classification
# substituted for that argument -- a formal that is free in this context.
ibpart_def_line=$(get_unique_line "under-applied indexed subset constructor" '$_def_extraction_indexed.ibpart:')
ibpart_lam=$(extract_unique_symbol "under-applied indexed subset constructor body" "$ibpart_def_line" '\$_lam_[0-9]+' '\$_lam_[0-9]+')
[ "$ibpart_def_line" = "\$_def_extraction_indexed.ibpart: (extraction_indexed.ibpart = $ibpart_lam)" ] ||
  fail "under-applied indexed subset constructor is not lifted to a single lambda"
ibpart_lam_line=$(get_unique_line "under-applied indexed subset constructor lambda" "$ibpart_lam:")
parse_binders "under-applied indexed subset constructor lambda" "$ibpart_lam_line" universal 1 ibpart_lam_binders
ibpart_carrier=${ibpart_lam_binders[0]}
[ "$ibpart_lam_line" = "$ibpart_lam: ![$ibpart_carrier : \$Any]: ((($ibpart_lam @ $ibpart_carrier) = $ibpart_carrier))" ] ||
  fail "under-applied indexed subset constructor does not collapse to its carrier"

ibpart_bound="(Corelib.Init.Datatypes.S @ (Corelib.Init.Datatypes.S @ (Corelib.Init.Datatypes.S @ (Corelib.Init.Datatypes.S @ (Corelib.Init.Datatypes.S @ Corelib.Init.Datatypes.O)))))"
ibpart_typeof_line=$(get_unique_line "under-applied indexed subset constructor typing axiom" '$_typeof_extraction_indexed.ibpart$applied:')
parse_binders "under-applied indexed subset constructor typing axiom" "$ibpart_typeof_line" universal 1 ibpart_typeof_binders
ibpart_k=${ibpart_typeof_binders[0]}
require_text "under-applied indexed subset constructor types its exact residual binder" "$ibpart_typeof_line" "((\$HasType @ $ibpart_k) @ Corelib.Init.Datatypes.nat)"
require_text_count_exact "under-applied indexed subset constructor instantiates its payload and result at the occurrence index" "$ibpart_typeof_line" "((=> @ ((Corelib.Init.Peano.lt @ $ibpart_k) @ $ibpart_bound)) @ ((\$HasType @ (extraction_indexed.ibpart @ $ibpart_k)) @ (extraction_indexed.ibounded @ $ibpart_bound)))" 1
forbid_pattern "under-applied indexed subset constructor leaves no index formal free" '^\$_typeof_extraction_indexed\.ibpart:.*[$]Anonymous'

# An indexed subset whose fields depend on a parameter is not a uniform
# declaration-level subset.  It must stay nominal at occurrences while its
# structural axioms remain enabled, or injectivity would recover distinct
# indices from equality of the collapsed carriers.
require_pattern "parameter-dependent indexed subset keeps constructor injectivity" '^\$_inj_extraction_indexed\.IndexedPolySubset:.*extraction_indexed\.IndexedPolySubset'
require_pattern "parameter-dependent indexed subset keeps inversion" '^\$_inversion_extraction_indexed\.indexed_poly_subset:'
require_pattern "parameter-dependent indexed subset projector keeps its constructor" '^\$_def_extraction_indexed\.indexed_poly_value[$]IndexedPolySubset:.*extraction_indexed\.IndexedPolySubset'
indexed_poly_value_line=$(get_unique_line "parameter-dependent indexed subset projector" '$_def_extraction_indexed.indexed_poly_value$IndexedPolySubset:')
parse_binders "parameter-dependent indexed subset projector" "$indexed_poly_value_line" universal 3 indexed_poly_value_binders
indexed_poly_value_a=${indexed_poly_value_binders[0]}
indexed_poly_value_n=${indexed_poly_value_binders[1]}
indexed_poly_value_x=${indexed_poly_value_binders[2]}
require_text_count_exact "parameter-dependent indexed subset projector fords its constructor index" "$indexed_poly_value_line" "(((extraction_indexed.indexed_poly_value @ $indexed_poly_value_a) @ $indexed_poly_value_n) @ (((extraction_indexed.IndexedPolySubset @ $indexed_poly_value_a) @ $indexed_poly_value_n) @ $indexed_poly_value_x)) = $indexed_poly_value_x)" 1

fromok_line=$(get_unique_line "fromok definition" '$_def_extraction_indexed.fromok:')
parse_binders "fromok definition" "$fromok_line" universal 2 fromok_binders
fromok_n=${fromok_binders[0]}
fromok_m=${fromok_binders[1]}
require_text_count_exact "fromok singleton match is unconditional" "$fromok_line" "((extraction_indexed.fromok @ $fromok_n) @ $fromok_m) = (Corelib.Init.Datatypes.S @ $fromok_n)" 1
forbid_pattern "fromok definition has no index or proof premise" '^\$_def_extraction_indexed\.fromok:.*=> @'

fromok_typeof_line=$(get_unique_line "fromok typing axiom" '$_typeof_extraction_indexed.fromok$applied:')
parse_binders "fromok typing axiom" "$fromok_typeof_line" universal 2 fromok_typeof_binders
fromok_n=${fromok_typeof_binders[0]}
fromok_m=${fromok_typeof_binders[1]}
require_text "fromok typing axiom types its exact parameter" "$fromok_typeof_line" "((\$HasType @ $fromok_n) @ Corelib.Init.Datatypes.nat)"
require_text "fromok typing axiom types its exact index" "$fromok_typeof_line" "((\$HasType @ $fromok_m) @ Corelib.Init.Datatypes.nat)"
require_text_count_exact "fromok typing axiom correlates its Prop premise" "$fromok_typeof_line" "((=> @ ((extraction_indexed.okp @ $fromok_n) @ $fromok_m)) @ ((\$HasType @ ((extraction_indexed.fromok @ $fromok_n) @ $fromok_m)) @ Corelib.Init.Datatypes.nat))" 1

cast_line=$(get_unique_line "cast definition" '$_def_extraction_indexed.cast:')
parse_binders "cast definition" "$cast_line" universal 3 cast_binders
cast_a=${cast_binders[0]}
cast_b=${cast_binders[1]}
cast_x=${cast_binders[2]}
require_text_count_exact "cast erases transport to its exact payload binder" "$cast_line" "(((extraction_indexed.cast @ $cast_a) @ $cast_b) @ $cast_x) = $cast_x)" 1
forbid_pattern "cast definition has no equality premise" '^\$_def_extraction_indexed\.cast:.*=> @'
cast_typeof_line=$(get_unique_line "cast typing axiom" '$_typeof_extraction_indexed.cast:')
cast_type_symbol=$(extract_unique_symbol "cast typing helper" "$cast_typeof_line" '\$_type_[0-9]+' '\$_type_[0-9]+')
cast_type_line=$(get_unique_line "cast typing helper definition" "$cast_type_symbol:")
parse_binders "cast typing helper" "$cast_type_line" universal 4 cast_type_binders
cast_function=${cast_type_binders[0]}
cast_source=${cast_type_binders[1]}
cast_target=${cast_type_binders[2]}
cast_payload=${cast_type_binders[3]}
require_text_count_exact "cast typing helper self-types its exact outer function binder" "$cast_type_line" "((\$HasType @ $cast_function) @ $cast_type_symbol)" 1
require_text "cast typing helper types its exact source binder" "$cast_type_line" "((\$HasType @ $cast_source) @ Type)"
require_text "cast typing helper types its exact target binder" "$cast_type_line" "((\$HasType @ $cast_target) @ Type)"
require_text_count_exact "cast typing helper correlates its exact source and target binders" "$cast_type_line" "((=> @ ($cast_source = $cast_target)) @ ![$cast_payload : \$Any]" 1
require_text_count_exact "cast typing helper correlates its function, payload, source, and target binders" "$cast_type_line" "((=> @ ((\$HasType @ $cast_payload) @ $cast_source)) @ ((\$HasType @ ((($cast_function @ $cast_source) @ $cast_target) @ $cast_payload)) @ $cast_target))" 1

vhead_line=$(get_unique_line "indexed vhead vcons equation" '$_def_extraction_indexed.vhead$vcons:')
parse_binders "indexed vhead vcons equation" "$vhead_line" universal 5 vhead_binders
vhead_a=${vhead_binders[0]}
vhead_outer_n=${vhead_binders[1]}
vhead_constructor_n=${vhead_binders[2]}
vhead_payload=${vhead_binders[3]}
vhead_tail=${vhead_binders[4]}
require_text_count_exact "indexed vhead correlates its complete vcons pattern and result" "$vhead_line" "(((extraction_indexed.vhead @ $vhead_a) @ $vhead_outer_n) @ ((((extraction_indexed.vcons @ $vhead_a) @ $vhead_constructor_n) @ $vhead_payload) @ $vhead_tail)) = $vhead_payload)" 1
forbid_pattern "indexed vhead prunes the impossible vnil equation" '^\$_def_extraction_indexed\.vhead[$]vnil:'
forbid_pattern "indexed vhead equation has no legacy index premise" '^\$_def_extraction_indexed\.vhead[$].*=> @'

dheight2_line=$(get_unique_line "dheight2 successor equation" '$_def_extraction_indexed.dheight2$dbox_succ:')
parse_binders "dheight2 successor equation" "$dheight2_line" universal 3 dheight2_binders
dheight2_outer=${dheight2_binders[0]}
dheight2_n=${dheight2_binders[1]}
dheight2_payload=${dheight2_binders[2]}
require_text_count_exact "dheight2 correlates its successor pattern and result" "$dheight2_line" "((extraction_indexed.dheight2 @ $dheight2_outer) @ (((extraction_deptypes.dbox_succ @ extraction_deptypes.dred) @ $dheight2_n) @ $dheight2_payload)) = (Corelib.Init.Datatypes.S @ $dheight2_n)" 1
forbid_pattern "dheight2 prunes the clashing zero equation" '^\$_def_extraction_indexed\.dheight2[$]dbox_zero:'
forbid_pattern "dheight2 successor equation is unconditional" '^\$_def_extraction_indexed\.dheight2[$]dbox_succ:.*=> @'

# Prop singleton matches collapse to their sole branch.  Their inversion axioms
# still pin the index equation used when the propositions occur as assumptions.
isT_line=$(get_unique_line "isT inversion" '$_inversion_extraction_indexed.isT:')
parse_binders "isT inversion" "$isT_line" universal 1 isT_binders
isT_index=${isT_binders[0]}
require_text_count_exact "isT inversion correlates its premise and index" "$isT_line" "![$isT_index : \$Any]: (((=> @ (extraction_indexed.isT @ $isT_index)) @ ($isT_index = Corelib.Init.Datatypes.nat)))" 1

fromisT_line=$(get_unique_line "fromisT definition" '$_def_extraction_indexed.fromisT:')
parse_binders "fromisT definition" "$fromisT_line" universal 1 fromisT_binders
fromisT_t=${fromisT_binders[0]}
require_text_count_exact "fromisT returns zero for its exact source binder" "$fromisT_line" "(extraction_indexed.fromisT @ $fromisT_t) = Corelib.Init.Datatypes.O" 1
forbid_pattern "fromisT definition has no singleton premise" '^\$_def_extraction_indexed\.fromisT:.*=> @'

fromisT_typeof_line=$(get_unique_line "fromisT typing axiom" '$_typeof_extraction_indexed.fromisT$applied:')
parse_binders "fromisT typing axiom" "$fromisT_typeof_line" universal 1 fromisT_typeof_binders
fromisT_t=${fromisT_typeof_binders[0]}
require_text_count_exact "fromisT typing correlates its type, premise, application, and result" "$fromisT_typeof_line" "((=> @ ((\$HasType @ $fromisT_t) @ Type)) @ ((=> @ (extraction_indexed.isT @ $fromisT_t)) @ ((\$HasType @ (extraction_indexed.fromisT @ $fromisT_t)) @ $fromisT_t)))" 1

istrue_line=$(get_unique_line "istrue inversion" '$_inversion_extraction_indexed.istrue:')
parse_binders "istrue inversion" "$istrue_line" universal 1 istrue_binders
istrue_index=${istrue_binders[0]}
istrue_enum="((| @ ($istrue_index = Corelib.Init.Datatypes.true)) @ ($istrue_index = Corelib.Init.Datatypes.false))"
require_text_count_exact "istrue inversion correlates its premise and index" "$istrue_line" "![$istrue_index : \$Any]: (((=> @ (extraction_indexed.istrue @ $istrue_index)) @ ($istrue_index = Corelib.Init.Datatypes.true)))" 1
forbid_text "istrue inversion does not guard its boolean index" "$istrue_line" "$istrue_enum"

fromtrue_line=$(get_unique_line "fromtrue definition" '$_def_extraction_indexed.fromtrue:')
parse_binders "fromtrue definition" "$fromtrue_line" universal 1 fromtrue_binders
fromtrue_b=${fromtrue_binders[0]}
require_text_count_exact "fromtrue returns true for its exact source binder" "$fromtrue_line" "(extraction_indexed.fromtrue @ $fromtrue_b) = Corelib.Init.Datatypes.true" 1
forbid_pattern "fromtrue definition has no singleton premise" '^\$_def_extraction_indexed\.fromtrue:.*=> @'

fromtrue_typeof_line=$(get_unique_line "fromtrue typing axiom" '$_typeof_extraction_indexed.fromtrue$applied:')
parse_binders "fromtrue typing axiom" "$fromtrue_typeof_line" universal 1 fromtrue_typeof_binders
fromtrue_b=${fromtrue_typeof_binders[0]}
require_text_count_exact "fromtrue typing correlates its enum guard, premise, and result" "$fromtrue_typeof_line" "((=> @ ((\$HasType @ $fromtrue_b) @ Corelib.Init.Datatypes.bool)) @ ((=> @ (extraction_indexed.istrue @ $fromtrue_b)) @ ((\$HasType @ (extraction_indexed.fromtrue @ $fromtrue_b)) @ Corelib.Init.Datatypes.bool)))" 1

jmeq_line=$(get_unique_line "JMeq singleton definition" '$_def_extraction_indexed.jmeq_match:')
parse_binders "JMeq singleton definition" "$jmeq_line" universal 4 jmeq_binders
jmeq_a=${jmeq_binders[0]}
jmeq_b=${jmeq_binders[1]}
jmeq_x=${jmeq_binders[2]}
jmeq_y=${jmeq_binders[3]}
require_text_count_exact "JMeq singleton match returns its exact source payload" "$jmeq_line" "((((extraction_indexed.jmeq_match @ $jmeq_a) @ $jmeq_b) @ $jmeq_x) @ $jmeq_y) = $jmeq_x)" 1
forbid_pattern "JMeq match definition has no proof premise" '^\$_def_extraction_indexed\.jmeq_match:.*=> @'

jmeq_typeof_line=$(get_unique_line "JMeq match typing axiom" '$_typeof_extraction_indexed.jmeq_match$applied:')
parse_binders "JMeq match typing axiom" "$jmeq_typeof_line" universal 4 jmeq_typeof_binders
jmeq_a=${jmeq_typeof_binders[0]}
jmeq_b=${jmeq_typeof_binders[1]}
jmeq_x=${jmeq_typeof_binders[2]}
jmeq_y=${jmeq_typeof_binders[3]}
require_text "JMeq typing types its exact source type" "$jmeq_typeof_line" "((\$HasType @ $jmeq_a) @ Type)"
require_text "JMeq typing types its exact target type" "$jmeq_typeof_line" "((\$HasType @ $jmeq_b) @ Type)"
require_text "JMeq typing correlates its source payload and type" "$jmeq_typeof_line" "((\$HasType @ $jmeq_x) @ $jmeq_a)"
require_text "JMeq typing correlates its target payload and type" "$jmeq_typeof_line" "((\$HasType @ $jmeq_y) @ $jmeq_b)"
require_text_count_exact "JMeq typing correlates its premise and result application" "$jmeq_typeof_line" "((=> @ ((((Stdlib.Logic.JMeq.JMeq @ $jmeq_a) @ $jmeq_x) @ $jmeq_b) @ $jmeq_y)) @ ((\$HasType @ ((((extraction_indexed.jmeq_match @ $jmeq_a) @ $jmeq_b) @ $jmeq_x) @ $jmeq_y)) @ $jmeq_a))" 1

# Corpus-wide shallowness gates for the covered constants.  WF-gated idiv
# definitions and explicit stdlib structural snapshots are checked separately.
forbid_pattern "covered extraction definitions do not mention erased packages" '^\$_def_extraction_deptypes\.(h|safe_pred|pval|beq|between|tag|vhead)[:$].*Corelib\.Init\.Specif\.(sig|sig2|exist|exist2|proj1_sig)'

# WF recursion: Program Fixpoint/Fix_sub idiv and the bare Fix/Fix_F fixtures
# expose only premised unfolding equations.  The erased b <> 0 premise is
# mandatory on the top-level link and on recursive/zero branches.
require_pattern "idiv link has the b nonzero premise" '^\$_def_extraction_deptypes\.idiv[$]link:.*=> @ \(~ @ \([^)]*_b = Corelib\.Init\.Datatypes\.O\)\).*le_lt_dec'
require_pattern "idiv recursive branch has the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]left:.*=> @ \(~ @ \(v_CANONICAL_1 = Corelib\.Init\.Datatypes\.O\)\).*extraction_deptypes\.idiv_func.*Corelib\.Init\.Nat\.sub'
require_pattern "idiv zero branch keeps the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]right:.*=> @ \(~ @ \(v_CANONICAL_1 = Corelib\.Init\.Datatypes\.O\)\).*Corelib\.Init\.Datatypes\.O'
require_pattern "idiv2 link has the b nonzero premise" '^\$_def_extraction_deptypes\.idiv2[$]link:.*=> @ \(~ @ \(0_b = Corelib\.Init\.Datatypes\.O\)\).*le_lt_dec'
require_pattern "idiv3 link has the b nonzero premise" '^\$_def_extraction_deptypes\.idiv3[$]link:.*=> @ \(~ @ \(0_b = Corelib\.Init\.Datatypes\.O\)\).*le_lt_dec'
require_pattern "idiv2 recursive branch has the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]left:.*=> @ \(~ @ \(v_CANONICAL_0 = Corelib\.Init\.Datatypes\.O\)\).*extraction_deptypes\.idiv2 @ v_CANONICAL_0.*Corelib\.Init\.Nat\.sub'
require_pattern "idiv3 recursive branch has the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]left:.*=> @ \(~ @ \(v_CANONICAL_0 = Corelib\.Init\.Datatypes\.O\)\).*extraction_deptypes\.idiv3 @ v_CANONICAL_0.*Corelib\.Init\.Nat\.sub'
require_pattern "idiv2 zero branch keeps the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]right:.*=> @ \(~ @ \(v_CANONICAL_0 = Corelib\.Init\.Datatypes\.O\)\).*Corelib\.Init\.Datatypes\.O'
require_pattern "idiv3 zero branch keeps the b nonzero premise" '^\$_case_Corelib\.Init\.Specif\.sumbool[$][0-9]+[$]right:.*=> @ \(~ @ \(v_CANONICAL_0 = Corelib\.Init\.Datatypes\.O\)\).*Corelib\.Init\.Datatypes\.O'
for wf_name in idiv idiv2 idiv3; do
  wf_pattern='^\$_def_extraction_deptypes\.'"$wf_name"'[$][^:]*:.*le_lt_dec'
  if grep -E "$wf_pattern" "$out" | grep -Ev '=> @ \(~ @ \([^)]* = Corelib\.Init\.Datatypes\.O\)\)' >/dev/null; then
    fail "$wf_name must not expose an unpremised le_lt_dec definition"
  fi
done
require_count_exact "Acc_rect emits one definition with an Acc premise" '^\$_def_Corelib\.Init\.Wf\.Acc_rect:.*=> @ \(\(\(Corelib\.Init\.Wf\.Acc @ 0_A\) @ 1_R\) @ 5_x\)' 1
acc_rect_line=$(get_unique_line "Acc_rect definition" '$_def_Corelib.Init.Wf.Acc_rect:')
require_text_count_exact "Acc_rect definition carries exactly one Acc premise" "$acc_rect_line" '=> @ (((Corelib.Init.Wf.Acc' 1

# -----------------------------------------------------------------------------
# Stdlib regression constants: structural snapshots enforced now.
# -----------------------------------------------------------------------------

require_pattern "Nat.add zero split equation" '^\$_def_Corelib\.Init\.Nat\.add[$]O:'
require_pattern "Nat.add successor split equation" '^\$_def_Corelib\.Init\.Nat\.add[$]S:'
forbid_pattern "Nat.add split equations are guard/existential/disjunction free" '^\$_def_Corelib\.Init\.Nat\.add[$].*(\$HasType|\?\[|[|])'

require_count_at_least "List.app has split definition axioms" '^\$_def_Corelib\.Init\.Datatypes\.app[$]' 2
require_pattern "List.app split mentions nil" '^\$_def_Corelib\.Init\.Datatypes\.app[$]nil:.*Corelib\.Init\.Datatypes\.nil'
require_pattern "List.app split mentions cons" '^\$_def_Corelib\.Init\.Datatypes\.app[$]cons:.*Corelib\.Init\.Datatypes\.cons'

require_pattern "List.Forall has an inversion axiom" '^\$_inversion_Corelib\.Lists\.ListDef\.Forall:'
eq_rect_line=$(get_unique_line "eq_rect generic definition" '$_def_Corelib.Init.Logic.eq_rect:')
parse_binders "eq_rect generic definition" "$eq_rect_line" universal 5 eq_rect_binders
eq_rect_a=${eq_rect_binders[0]}
eq_rect_x=${eq_rect_binders[1]}
eq_rect_p=${eq_rect_binders[2]}
eq_rect_f=${eq_rect_binders[3]}
eq_rect_y=${eq_rect_binders[4]}
require_text_count_exact "eq_rect generic singleton equation" "$eq_rect_line" "Corelib.Init.Logic.eq_rect @ $eq_rect_a) @ $eq_rect_x) @ $eq_rect_p) @ $eq_rect_f) @ $eq_rect_y) = $eq_rect_f" 1
if [[ "$eq_rect_line" == *'=> @'* ]]; then
  fail "eq_rect generic singleton equation must be unconditional"
fi
require_pattern "eq_ind has a translated formula" '^Corelib\.Init\.Logic\.eq_ind:'
require_pattern "eq_ind_r has a translated formula" '^Corelib\.Init\.Logic\.eq_ind_r:'
forbid_pattern "eq_ind has no synthetic definition" '^\$_def_Corelib\.Init\.Logic\.eq_ind:'
forbid_pattern "eq_ind_r has no synthetic definition" '^\$_def_Corelib\.Init\.Logic\.eq_ind_r:'
require_pattern "proj1 has a translated formula" '^Corelib\.Init\.Logic\.proj1:'
require_pattern "Acc_rect has a type axiom" '^\$_typeof_Corelib\.Init\.Wf\.Acc_rect:'
require_count_at_least "Nat.eq_dec has a definition axiom" '^\$_def_Stdlib\.Arith\.PeanoNat\.Nat\.eq_dec:' 1

# Applied indexed reflect guards expand shallowly.  Generated proposition IDs
# are deliberately parsed from the eqb_spec typing line, so each tag is tied to
# the definition of its exact proposition helper.  The residual index equations
# name Nat.eqb itself: the guard recognizes the occurrence under the same
# budgeted head normalization as the case path, so it does not unfold the
# boolean test into a lifted fixpoint copy that nothing relates back to the
# constant the rest of the problem speaks of.
nat_eqb_spec_line=$(get_unique_line "Nat.eqb_spec typing axiom" '$_typeof_Stdlib.Arith.PeanoNat.Nat.eqb_spec$applied:')
parse_binders "Nat.eqb_spec typing axiom" "$nat_eqb_spec_line" universal 2 nat_eqb_spec_binders
nat_eqb_x=${nat_eqb_spec_binders[0]}
nat_eqb_y=${nat_eqb_spec_binders[1]}
nat_eqb_true_prop=$(extract_unique_symbol "Nat.eqb_spec ReflectT proposition" "$nat_eqb_spec_line" 'ReflectT @ \(\(\$_prop_[0-9]+' '\$_prop_[0-9]+')
nat_eqb_false_prop=$(extract_unique_symbol "Nat.eqb_spec ReflectF proposition" "$nat_eqb_spec_line" 'ReflectF @ \(\(\$_prop_[0-9]+' '\$_prop_[0-9]+')
nat_eqb_bool='Corelib.Init.Nat.eqb'
assert_binary_prop_is_equality "Nat.eqb_spec ReflectT proposition" "$nat_eqb_true_prop"
assert_binary_prop_is_equality "Nat.eqb_spec ReflectF proposition" "$nat_eqb_false_prop"
require_text "Nat.eqb_spec types its exact x binder" "$nat_eqb_spec_line" "((\$HasType @ $nat_eqb_x) @ Corelib.Init.Datatypes.nat)"
require_text "Nat.eqb_spec types its exact y binder" "$nat_eqb_spec_line" "((\$HasType @ $nat_eqb_y) @ Corelib.Init.Datatypes.nat)"
require_text_count_exact "Nat.eqb_spec names the boolean constant in both residual equations" "$nat_eqb_spec_line" "$nat_eqb_bool" 2

nat_eqb_true_branch="((& @ (((Stdlib.Arith.PeanoNat.Nat.eqb_spec @ $nat_eqb_x) @ $nat_eqb_y) = (Corelib.Init.Datatypes.ReflectT @ (($nat_eqb_true_prop @ $nat_eqb_x) @ $nat_eqb_y)))) @ ((& @ ($nat_eqb_x = $nat_eqb_y)) @ ((($nat_eqb_bool @ $nat_eqb_x) @ $nat_eqb_y) = Corelib.Init.Datatypes.true)))"
nat_eqb_false_branch="((& @ (((Stdlib.Arith.PeanoNat.Nat.eqb_spec @ $nat_eqb_x) @ $nat_eqb_y) = (Corelib.Init.Datatypes.ReflectF @ (($nat_eqb_false_prop @ $nat_eqb_x) @ $nat_eqb_y)))) @ ((& @ (~ @ ($nat_eqb_x = $nat_eqb_y))) @ ((($nat_eqb_bool @ $nat_eqb_x) @ $nat_eqb_y) = Corelib.Init.Datatypes.false)))"
require_text_count_exact "Nat.eqb_spec true branch correlates its outer binders, tag proposition, payload, and boolean helper" "$nat_eqb_spec_line" "$nat_eqb_true_branch" 1
require_text_count_exact "Nat.eqb_spec false branch correlates its outer binders, tag proposition, payload, and boolean helper" "$nat_eqb_spec_line" "$nat_eqb_false_branch" 1

forbid_pattern "Nat.eqb_spec unfolds no boolean index into a lifted fixpoint" '^\$_typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eqb_spec(\$applied)?:.*\$_fix_'
forbid_pattern "Nat.eqb_spec has no nominal reflect guard" '^\$_typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eqb_spec(\$applied)?:.*\$HasType.*Corelib\.Init\.Datatypes\.reflect'

require_pattern "sumbool has an inversion axiom" '^\$_inversion_Corelib\.Init\.Specif\.sumbool:'
introT_line=$(get_unique_line "introT formula" 'Corelib.ssr.ssrbool.introT:')
parse_binders "introT formula" "$introT_line" universal 3 introT_binders
introT_p=${introT_binders[0]}
introT_b=${introT_binders[1]}
introT_value=${introT_binders[2]}
require_text "introT types its exact proposition binder" "$introT_line" "((\$HasType @ $introT_p) @ Prop)"
require_text "introT states its boolean guard by the membership atom at its exact binder" "$introT_line" "((\$HasType @ $introT_b) @ Corelib.Init.Datatypes.bool)"
require_text "introT states its reflect guard by the membership atom at its exact binders" "$introT_line" "((\$HasType @ $introT_value) @ ((Corelib.Init.Datatypes.reflect @ $introT_p) @ $introT_b))"
require_text_count_exact "introT correlates its exact proposition and boolean binders in the result" "$introT_line" "((=> @ $introT_p) @ (Corelib.Init.Datatypes.is_true @ $introT_b))" 1
reflect_member_line=$(get_membership_definition "reflect membership definition" '(Corelib.Init.Datatypes.reflect @')
parse_binders "reflect membership definition" "$reflect_member_line" universal 3 reflect_binders
reflect_p=${reflect_binders[0]}
reflect_b=${reflect_binders[1]}
reflect_value=${reflect_binders[2]}
require_text "the reflect membership definition is at its own binders" "$reflect_member_line" "((<=> @ ((\$HasType @ $reflect_value) @ ((Corelib.Init.Datatypes.reflect @ $reflect_p) @ $reflect_b)))"
require_text_count_exact "the reflect true branch correlates its exact binders, payload, and index" "$reflect_member_line" "((& @ ($reflect_value = (Corelib.Init.Datatypes.ReflectT @ $reflect_p))) @ ((& @ $reflect_p) @ ($reflect_b = Corelib.Init.Datatypes.true)))" 1
require_text_count_exact "the reflect false branch correlates its exact binders, payload, and index" "$reflect_member_line" "((& @ ($reflect_value = (Corelib.Init.Datatypes.ReflectF @ $reflect_p))) @ ((& @ (~ @ $reflect_p)) @ ($reflect_b = Corelib.Init.Datatypes.false)))" 1
require_pattern "parameter-dependent sig keeps its inversion axiom" '^\$_inversion_Corelib\.Init\.Specif\.sig:'
require_pattern "parameter-dependent sig keeps constructor injectivity" '^\$_inj_Corelib\.Init\.Specif\.exist:'
require_pattern "prod has an inversion axiom" '^\$_inversion_Corelib\.Init\.Datatypes\.prod:'
require_count_at_least "Vector.hd has a definition axiom" '^\$_def_Stdlib\.Vectors\.VectorDef\.hd:' 1
require_count_at_least "Streams.hd has a split definition axiom" '^\$_def_Stdlib\.Streams\.Streams\.hd[$]' 1
require_pattern "typeclass method projection is translated" '^Corelib\.Classes\.RelationClasses\.Equivalence_Reflexive:'

# The two [hammer_transl] goals over [memo_ref] differ only in the sort of the
# hypothesis [Hp], whose type the erasure memo key does not record: a hypothesis
# reaches the translation as a constant, so both occurrences key identically.
# The tactic re-translates through remove_def and reinit rather than cleanup, so
# a memo surviving the first goal would replay its verdict on the second and
# silently lose the membership definition of the refinement.
mapfile -t memo_goal_lines < <(lines_with_prefix '_HAMMER_GOAL: ')
if [ "${#memo_goal_lines[@]}" -ne 2 ]; then
  fail "memo lifecycle goals (expected two translated goals; found ${#memo_goal_lines[@]})"
fi
memo_set_line=${memo_goal_lines[0]}
memo_prop_line=${memo_goal_lines[1]}
parse_binders "memo_ref informative-parameter goal" "$memo_set_line" universal 1 memo_set_binders
parse_binders "memo_ref propositional-parameter goal" "$memo_prop_line" universal 1 memo_prop_binders
memo_set_r=${memo_set_binders[0]}
memo_prop_r=${memo_prop_binders[0]}
require_text "memo_ref at an informative parameter keeps its plain typing atom" "$memo_set_line" "((\$HasType @ $memo_set_r) @ ((extraction_transl.memo_ref @ Corelib.Init.Datatypes.nat) @ Hp))"
require_text "memo_ref at a propositional parameter states its membership atom" "$memo_prop_line" "((\$HasType @ $memo_prop_r) @ ((extraction_transl.memo_ref @ Corelib.Init.Datatypes.nat) @ Hp))"
memo_member_line=$(get_membership_definition "memo_ref at a propositional parameter only has a membership definition" '((extraction_transl.memo_ref @ Corelib.Init.Datatypes.nat) @ Hp)')
parse_binders "memo_ref membership definition" "$memo_member_line" universal 1 memo_member_binders
require_text "memo_ref at a propositional parameter is defined by its carrier and payload" "$memo_member_line" "((& @ ((\$HasType @ ${memo_member_binders[0]}) @ Corelib.Init.Datatypes.nat)) @ (Hp @ ${memo_member_binders[0]}))"

printf 'extraction_transl assertions passed\n'
