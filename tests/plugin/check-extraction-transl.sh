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
entails "$dump_dir/between.p" '^\$_(def_extraction_deptypes\.between$|lam_|typeof_extraction_deptypes\.between\$applied$|member_)' \
  "between has an unboxed definition axiom" '![N]: {extraction_deptypes.between_$a1}(N) = N' \
  "between states both payloads of its sig2 package" \
  '![N]: ({Corelib.Init.Datatypes.nat_$t}(N) => (p({Corelib.Init.Peano.le_$a2}(N, {extraction_deptypes.between_$a1}(N))) & p({Corelib.Init.Peano.le_$a2}({extraction_deptypes.between_$a1}(N), {Corelib.Init.Datatypes.S_$a1}(N)))))'
forbid_pattern "between definition must not mention exist2" '^\$_def_extraction_deptypes\.between:.*Corelib\.Init\.Specif\.exist2'

# tag: prod-with-Prop is a per-instance subset; pair erases to the informative
# first component and the result guard carries the equality payload.
entails "$dump_dir/tag.p" '^\$_def_extraction_deptypes\.tag$' \
  "tag has an unboxed definition axiom" '![N]: {extraction_deptypes.tag_$a1}(N) = N'
entails "$dump_dir/tag.p" '^\$_typeof_extraction_deptypes\.tag\$applied$' \
  "tag type axiom states the carrier of its prod" \
  '![N]: ({Corelib.Init.Datatypes.nat_$t}(N) => {Corelib.Init.Datatypes.nat_$t}({extraction_deptypes.tag_$a1}(N)))'
tag_typeof_line=$(get_unique_line "tag type axiom" '$_typeof_extraction_deptypes.tag$applied:' | canon_lines)
require_text "tag type axiom states the payload of its prod" "$tag_typeof_line" '((& @ (($HasType @ (extraction_deptypes.tag @ var_0_n_1)) @ Corelib.Init.Datatypes.nat)) @ (var_0_n_1 = var_0_n_1))'
forbid_pattern "tag type axiom must not keep a prod HasType atom" '^\$_typeof_extraction_deptypes\.tag(\$applied)?:.*Corelib\.Init\.Datatypes\.prod'

# Indexed-family match: vhead is a normal split-pattern equation over Vector.t;
# it must not introduce existential case bodies in definition axioms.
entails "$dump_dir/extraction_deptypes.vhead.p" '^\$_def_extraction_deptypes\.vhead\$' \
  "vhead has a cons split equation" \
  '![A,N,H,M,T]: {extraction_deptypes.vhead_$a3}(A, N, {Stdlib.Vectors.VectorDef.cons_$a4}(A, H, M, T)) = H'
forbid_pattern "vhead split equations are existential-free" '^\$_def_extraction_deptypes\.vhead[$].*\?\['

# Forded split equations do not depend on index premises recovered from a
# scrutinee's declared type.  dsize and dheight therefore emit both equations
# unconditionally even though their declared types are type-level functions:
# each equation follows from the definition axioms alone, with no guard.
entails "$dump_dir/dsize.p" '^\$_def_extraction_deptypes\.dsize\$' \
  "dsize has an unconditional leaf equation" \
  '![N]: {extraction_deptypes.dsize_$a2}(N, {extraction_deptypes.dleaf}) = {Corelib.Init.Datatypes.O}' \
  "dsize correlates its node binders with the result" \
  '![N,M,X,T]: {extraction_deptypes.dsize_$a2}(N, {extraction_deptypes.dnode_$a3}(M, X, T)) = {Corelib.Init.Datatypes.S_$a1}(M)'
entails "$dump_dir/dheight.p" '^\$_def_extraction_deptypes\.dheight\$' \
  "dheight has an unconditional zero equation" \
  '![N]: {extraction_deptypes.dheight_$a2}(N, {extraction_deptypes.dbox_zero_$a1}({extraction_deptypes.dred})) = {Corelib.Init.Datatypes.O}' \
  "dheight correlates its successor binders with the result" \
  '![N,M,B]: {extraction_deptypes.dheight_$a2}(N, {extraction_deptypes.dbox_succ_$a3}({extraction_deptypes.dred}, M, B)) = {Corelib.Init.Datatypes.S_$a1}(M)'

# The same rule makes a match through a type-level fixpoint translatable: the
# head normalizer takes the fixpoint iota step, and fording no longer needs an
# index guard read from the declared type either way.
entails "$dump_dir/dstack_size.p" '^\$_def_extraction_deptypes\.dstack_size\$' \
  "dstack_size has an unconditional leaf equation" \
  '![N]: {extraction_deptypes.dstack_size_$a2}(N, {extraction_deptypes.dleaf}) = {Corelib.Init.Datatypes.O}' \
  "dstack_size correlates its node binders with the result" \
  '![N,M,X,T]: {extraction_deptypes.dstack_size_$a2}(N, {extraction_deptypes.dnode_$a3}(M, X, T)) = {Corelib.Init.Datatypes.S_$a1}(M)'
require_pattern "dstack_size retains its typing axiom" '^\$_typeof_extraction_deptypes\.dstack_size:'

# A guard leaf is classified at the occurrence type, so it needs the same
# fixpoint iota step.  A collapsed refinement emits no inversion axiom either,
# so a leaf that failed to recognize the family would state nothing at all about
# the value rather than merely stating less: the typing axiom then would not
# yield the result type of an argument known only by its carrier and bound.
entails "$dump_dir/fstack_value.p" '^\$_(typeof_extraction_deptypes\.fstack_value$|type_|member_)' \
  "fstack_value states its refinement guard at the occurrence bound" \
  '![N,X]: (({Corelib.Init.Datatypes.nat_$t}(N) & {Corelib.Init.Datatypes.nat_$t}(X) & p({Corelib.Init.Peano.lt_$a2}(X, N))) => {Corelib.Init.Datatypes.nat_$t}({extraction_deptypes.fstack_value_$a2}(N, X)))'

# The nested outer match is known to inspect [dtree 0].  Rigid-clash pruning
# retains its leaf equation and removes the impossible successor-indexed node
# equation.  The link composes the two auxiliaries, the outer one applied to
# exactly the result of the inner option case, so both options reach the leaf.
dnested_leaf='{extraction_deptypes.dtree_$a1}({Corelib.Init.Datatypes.O})'
entails "$dump_dir/dnested.p" '^\$_(def_extraction_deptypes\.dnested\$|case_)' \
  "the outer case of dnested reads a Some payload through the inner case" \
  "{extraction_deptypes.dnested_\$a1}({Corelib.Init.Datatypes.Some_\$a2}($dnested_leaf, {extraction_deptypes.dleaf})) = {Corelib.Init.Datatypes.O}" \
  "the outer case of dnested reads the None default through the inner case" \
  "{extraction_deptypes.dnested_\$a1}({Corelib.Init.Datatypes.None_\$a1}($dnested_leaf)) = {Corelib.Init.Datatypes.O}"
dnested_link_line=$(get_unique_line "dnested link" '$_def_extraction_deptypes.dnested$link:' | canon_lines)
require_text "the outer case of dnested takes only the result of the inner case" "$dnested_link_line" '((extraction_deptypes.dnested @ 0_o) = ($_case_extraction_deptypes.dtree$1 @ ($_case_Corelib.Init.Datatypes.option$1 @ 0_o)))'
forbid_pattern "rigid clash prunes the outer node equation" '^\$_case_extraction_deptypes\.dtree[$][^:]*[$]dnode:'

# The compared indices are head-normalized where they are compared, not
# normalized in advance, so a computed index still exposes its constructor.
entails "$dump_dir/dcomputed.p" '^\$_def_extraction_deptypes\.dcomputed\$' \
  "a computed index keeps the branch it admits" \
  '![N,X,T]: {extraction_deptypes.dcomputed_$a1}({extraction_deptypes.dnode_$a3}(N, X, T)) = {Corelib.Init.Datatypes.S_$a1}(N)'
forbid_pattern "a computed index prunes the branch it clashes with" '^\$_def_extraction_deptypes\.dcomputed[$]dleaf:'

# That normalization is budgeted.  An index whose head the budget does not
# reach is undecided, and an undecided comparison prunes nothing: both branches
# survive, which costs an impossible equation rather than a reachable one.
entails "$dump_dir/dcomputed_deep.p" '^\$_def_extraction_deptypes\.dcomputed_deep\$' \
  "an index beyond the normalization budget keeps its leaf branch" \
  '{extraction_deptypes.dcomputed_deep_$a1}({extraction_deptypes.dleaf}) = {Corelib.Init.Datatypes.O}' \
  "an index beyond the normalization budget keeps its node branch" \
  '![N,X,T]: {extraction_deptypes.dcomputed_deep_$a1}({extraction_deptypes.dnode_$a3}(N, X, T)) = {Corelib.Init.Datatypes.S_$a1}(N)'

# Indexed-family fixtures: solved constructor arguments and erased proof fields
# make the split equations unconditional, while occurrence guards retain the
# informative payload and residual index equations.  An inversion stated with
# no guard on a binder follows only from an axiom that does not guard it.
entails "$dump_dir/breflect.p" '^\$_inversion_extraction_indexed\.breflect$' \
  "breflect inversion correlates constructor, payload, and index, guarding neither its proposition nor its index" \
  '![P,I,V]: ({extraction_indexed.breflect_$t}(P, I, V) => ((p(P) & I = {Corelib.Init.Datatypes.true} & V = {extraction_indexed.BReflectT_$a1}(P)) | (~ p(P) & I = {Corelib.Init.Datatypes.false} & V = {extraction_indexed.BReflectF_$a1}(P))))'
not_entails "$dump_dir/breflect.p" '^\$_inversion_extraction_indexed\.breflect$' \
  "breflect inversion keeps its BReflectF branch" \
  '![P,I,V]: ({extraction_indexed.breflect_$t}(P, I, V) => (p(P) & I = {Corelib.Init.Datatypes.true} & V = {extraction_indexed.BReflectT_$a1}(P)))' \
  "breflect inversion keeps its BReflectT branch" \
  '![P,I,V]: ({extraction_indexed.breflect_$t}(P, I, V) => (~ p(P) & I = {Corelib.Init.Datatypes.false} & V = {extraction_indexed.BReflectF_$a1}(P)))'
entails "$dump_dir/breflect.p" '^\$_member_' \
  "breflect membership definition states both branches" \
  '![P,I,V]: (({Prop_$t}(P) & {Corelib.Init.Datatypes.bool_$t}(I)) => ({extraction_indexed.breflect_$t}(P, I, V) <=> ((V = {extraction_indexed.BReflectT_$a1}(P) & p(P) & I = {Corelib.Init.Datatypes.true}) | (V = {extraction_indexed.BReflectF_$a1}(P) & ~ p(P) & I = {Corelib.Init.Datatypes.false}))))'

# The guard of the subject is its membership atom, and the index solves the
# argument of tg in its expansion, so the index keeps its guard.  The field of
# tg is the index, solved: it has no witness, and the consequent states the
# constructor at the index.
entails "$dump_dir/tagged.p" '^\$_inversion_extraction_indexed\.tagged$' \
  "tagged inversion states the field at its index" \
  '![I,V]: (({Corelib.Init.Datatypes.nat_$t}(I) & {extraction_indexed.tagged_$t}(I, V)) => V = {extraction_indexed.tg_$a1}(I))'
not_entails "$dump_dir/tagged.p" '^\$_inversion_extraction_indexed\.tagged$' \
  "tagged inversion keeps the guard of its solved index" \
  '![I,V]: ({extraction_indexed.tagged_$t}(I, V) => V = {extraction_indexed.tg_$a1}(I))'

entails "$dump_dir/okp.p" '^\$_inversion_extraction_indexed\.okp$' \
  "okp inversion correlates its family parameters and successor index, guarding neither" \
  '![N,I]: ({extraction_indexed.okp_$a2}(N, I) => I = {Corelib.Init.Datatypes.S_$a1}(N))'

entails "$dump_dir/vec.p" '^\$_inversion_extraction_indexed\.vec$' \
  "vec inversion states vnil and vcons with typed fields, guarding neither its parameter nor its index" \
  '![A,I,V]: ({extraction_indexed.vec_$t}(A, I, V) => ((I = {Corelib.Init.Datatypes.O} & V = {extraction_indexed.vnil_$a1}(A)) | ?[N,X,T]: ({Corelib.Init.Datatypes.nat_$t}(N) & t(X, A) & {extraction_indexed.vec_$t}(A, N, T) & I = {Corelib.Init.Datatypes.S_$a1}(N) & V = {extraction_indexed.vcons_$a4}(A, N, X, T))))'
not_entails "$dump_dir/vec.p" '^\$_inversion_extraction_indexed\.vec$' \
  "vec inversion keeps its vcons branch" \
  '![A,I,V]: ({extraction_indexed.vec_$t}(A, I, V) => (I = {Corelib.Init.Datatypes.O} & V = {extraction_indexed.vnil_$a1}(A)))' \
  "vec inversion keeps its vnil branch" \
  '![A,I,V]: ({extraction_indexed.vec_$t}(A, I, V) => ?[N,X,T]: (I = {Corelib.Init.Datatypes.S_$a1}(N) & V = {extraction_indexed.vcons_$a4}(A, N, X, T)))'

# The constructor argument a result index fords is not quantified again: it is
# the scrutinee's own index, so the branch equation binds it once.
entails "$dump_dir/untag.p" '^\$_def_extraction_indexed\.untag\$' \
  "untag fords its constructor index to the occurrence index" \
  '![N]: {extraction_indexed.untag_$a2}(N, {extraction_indexed.tg_$a1}(N)) = N'
not_entails "$dump_dir/untag.p" '^\$_def_extraction_indexed\.untag\$' \
  "untag does not quantify its forded constructor index again" \
  '![N,M]: {extraction_indexed.untag_$a2}(N, {extraction_indexed.tg_$a1}(M)) = M'

# The carrier equations of the indexed subset collapse the constructor and hold
# unconditionally.  A body reading the solved index instead of the carrier must
# equate the result with the scrutinee's index.  A fresh binder there would
# occur only on the right-hand side, and the collapse of the constructor to its
# carrier would then make any two indices equal.  istack_index is the same body
# behind a type-level fixpoint: the occurrence indices fording reads come from
# the scrutinee's declared type, so they depend on the fixpoint iota step of the
# head normalizer.
entails "$dump_dir/ibval.p" '^\$_def_extraction_indexed\.ibval\$' \
  "ibval correlates its carrier argument with the result" \
  '![N,C]: {extraction_indexed.ibval_$a2}(N, C) = C'
entails "$dump_dir/ibidx.p" '^\$_def_extraction_indexed\.ibidx\$' \
  "ibidx fords its solved index to the scrutinee index" \
  '![N,C]: {extraction_indexed.ibidx_$a2}(N, C) = N'
entails "$dump_dir/istack_index.p" '^\$_def_extraction_indexed\.istack_index\$' \
  "istack_index fords its solved index to the scrutinee index" \
  '![N,C]: {extraction_indexed.istack_index_$a2}(N, C) = N'

# Head normalization is budgeted, so a deep enough wrapper leaves the family
# unrecognized however far the normalizer is widened.  Nothing can be forded
# then, and the solved index would stay universally quantified while occurring
# only on the right-hand side of the branch equation -- which, once the
# constructor collapses to its carrier, equates every two indices.  The split
# equations are omitted instead, costing completeness rather than soundness.
forbid_pattern "an unrecognized indexed refinement emits no carrier-collapsed equation" '^\$_def_extraction_indexed\.istack_index_deep[$]'
require_pattern "an unrecognized indexed refinement keeps its typing axiom" '^\$_typeof_extraction_indexed\.istack_index_deep:'

entails "$dump_dir/ibval.p" '^\$_typeof_extraction_indexed\.ibval\$applied$' \
  "ibval typing axiom states its package by the membership atom at its bound" \
  '![N,B]: (({Corelib.Init.Datatypes.nat_$t}(N) & {extraction_indexed.ibounded_$t}(N, B)) => {Corelib.Init.Datatypes.nat_$t}({extraction_indexed.ibval_$a2}(N, B)))'
not_entails "$dump_dir/ibval.p" '^\$_typeof_extraction_indexed\.ibval\$applied$' \
  "ibval typing axiom keeps the membership guard of its package" \
  '![N,B]: ({Corelib.Init.Datatypes.nat_$t}(N) => {Corelib.Init.Datatypes.nat_$t}({extraction_indexed.ibval_$a2}(N, B)))'
entails "$dump_dir/ibval.p" '^\$_member_' \
  "ibounded is defined by its carrier and bound" \
  '![N,B]: ({extraction_indexed.ibounded_$t}(N, B) <=> ({Corelib.Init.Datatypes.nat_$t}(B) & {Corelib.Init.Peano.lt_$a2}(B, N)))'
entails "$dump_dir/ibounded.p" '^\$_typeof_extraction_indexed\.ibounded' \
  "indexed subset declaration has its ordinary type axiom" \
  '{$_arrow_$t}({Corelib.Init.Datatypes.nat}, {Type}, {extraction_indexed.ibounded})' \
  "indexed subset declaration has its applied typing axiom" \
  '![N]: ({Corelib.Init.Datatypes.nat_$t}(N) => {Type_$t}({extraction_indexed.ibounded_$a1}(N)))'
forbid_pattern "indexed subset constructor injectivity is skipped by default" '^\$_inj_extraction_indexed\.IBounded:'
forbid_pattern "indexed subset inversion is skipped by default" '^\$_inversion_extraction_indexed\.ibounded:'

# An under-applied constructor of an indexed subset is eta-expanded and then
# collapsed to its carrier.  The residual fields are typed through the argument
# the result index fords, so their payload must be instantiated at the
# occurrence's own index rather than at the index formal the classification
# substituted for that argument -- a formal that is free in this context.
entails "$dump_dir/ibpart.p" '^\$_(def_extraction_indexed\.ibpart$|lam_)' \
  "under-applied indexed subset constructor collapses to its carrier" \
  '![C]: {extraction_indexed.ibpart_$a1}(C) = C'
ibpart_bound='{Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Datatypes.O})))))'
entails "$dump_dir/ibpart.p" '^\$_typeof_extraction_indexed\.ibpart\$applied$' \
  "under-applied indexed subset constructor instantiates its payload and result at the occurrence index" \
  "![K]: (({Corelib.Init.Datatypes.nat_\$t}(K) & {Corelib.Init.Peano.lt_\$a2}(K, $ibpart_bound)) => {extraction_indexed.ibounded_\$t}($ibpart_bound, {extraction_indexed.ibpart_\$a1}(K)))"
not_entails "$dump_dir/ibpart.p" '^\$_typeof_extraction_indexed\.ibpart\$applied$' \
  "under-applied indexed subset constructor keeps the bound premise of its payload" \
  "![K]: ({Corelib.Init.Datatypes.nat_\$t}(K) => {extraction_indexed.ibounded_\$t}($ibpart_bound, {extraction_indexed.ibpart_\$a1}(K)))"
forbid_pattern "under-applied indexed subset constructor leaves no index formal free" '^\$_typeof_extraction_indexed\.ibpart:.*[$]Anonymous'

# An indexed subset whose fields depend on a parameter is not a uniform
# declaration-level subset.  It must stay nominal at occurrences while its
# structural axioms remain enabled, or injectivity would recover distinct
# indices from equality of the collapsed carriers.
require_pattern "parameter-dependent indexed subset keeps constructor injectivity" '^\$_inj_extraction_indexed\.IndexedPolySubset:.*extraction_indexed\.IndexedPolySubset'
require_pattern "parameter-dependent indexed subset keeps inversion" '^\$_inversion_extraction_indexed\.indexed_poly_subset:'
entails "$dump_dir/indexed_poly_value.p" '^\$_def_extraction_indexed\.indexed_poly_value\$' \
  "parameter-dependent indexed subset projector keeps its constructor and fords its index" \
  '![A,N,X]: {extraction_indexed.indexed_poly_value_$a3}(A, N, {extraction_indexed.IndexedPolySubset_$a3}(A, N, X)) = X'

entails "$dump_dir/fromok.p" '^\$_def_extraction_indexed\.fromok$' \
  "fromok singleton match is unconditional" \
  '![N,M]: {extraction_indexed.fromok_$a2}(N, M) = {Corelib.Init.Datatypes.S_$a1}(N)'
entails "$dump_dir/fromok.p" '^\$_typeof_extraction_indexed\.fromok\$applied$' \
  "fromok typing axiom correlates its Prop premise" \
  '![N,M]: (({Corelib.Init.Datatypes.nat_$t}(N) & {Corelib.Init.Datatypes.nat_$t}(M) & {extraction_indexed.okp_$a2}(N, M)) => {Corelib.Init.Datatypes.nat_$t}({extraction_indexed.fromok_$a2}(N, M)))'

# cast erases its transport; its type, reached through the ordinary typing
# axiom, carries the equality of source and target as a premise.
entails "$dump_dir/cast.p" '^\$_def_extraction_indexed\.cast$' \
  "cast erases transport to its exact payload binder" \
  '![A,B,X]: {extraction_indexed.cast_$a3}(A, B, X) = X'
entails "$dump_dir/cast.p" '^\$_(typeof_extraction_indexed\.cast$|type_)' \
  "cast typing correlates its source, target, equality premise, and payload" \
  '![A,B,X]: (({Type_$t}(A) & {Type_$t}(B) & A = B & t(X, A)) => t({extraction_indexed.cast_$a3}(A, B, X), B))'
not_entails "$dump_dir/cast.p" '^\$_(typeof_extraction_indexed\.cast$|type_)' \
  "cast typing keeps the equality premise of its transport" \
  '![A,B,X]: (({Type_$t}(A) & {Type_$t}(B) & t(X, A)) => t({extraction_indexed.cast_$a3}(A, B, X), B))'

entails "$dump_dir/extraction_indexed.vhead.p" '^\$_def_extraction_indexed\.vhead\$' \
  "indexed vhead correlates its complete vcons pattern and result" \
  '![A,N,M,X,T]: {extraction_indexed.vhead_$a3}(A, N, {extraction_indexed.vcons_$a4}(A, M, X, T)) = X'
forbid_pattern "indexed vhead prunes the impossible vnil equation" '^\$_def_extraction_indexed\.vhead[$]vnil:'

entails "$dump_dir/dheight2.p" '^\$_def_extraction_indexed\.dheight2\$' \
  "dheight2 correlates its successor pattern and result" \
  '![N,M,B]: {extraction_indexed.dheight2_$a2}(N, {extraction_deptypes.dbox_succ_$a3}({extraction_deptypes.dred}, M, B)) = {Corelib.Init.Datatypes.S_$a1}(M)'
forbid_pattern "dheight2 prunes the clashing zero equation" '^\$_def_extraction_indexed\.dheight2[$]dbox_zero:'

# Prop singleton matches collapse to their sole branch.  Their inversion axioms
# still pin the index equation used when the propositions occur as assumptions.
entails "$dump_dir/isT.p" '^\$_inversion_extraction_indexed\.isT$' \
  "isT inversion correlates its premise and index" \
  '![T]: ({extraction_indexed.isT_$a1}(T) => T = {Corelib.Init.Datatypes.nat})'
entails "$dump_dir/fromisT.p" '^\$_def_extraction_indexed\.fromisT$' \
  "fromisT returns zero for its exact source binder" \
  '![T]: {extraction_indexed.fromisT_$a1}(T) = {Corelib.Init.Datatypes.O}'
entails "$dump_dir/fromisT.p" '^\$_typeof_extraction_indexed\.fromisT\$applied$' \
  "fromisT typing correlates its type, premise, application, and result" \
  '![T]: (({Type_$t}(T) & {extraction_indexed.isT_$a1}(T)) => t({extraction_indexed.fromisT_$a1}(T), T))'
not_entails "$dump_dir/fromisT.p" '^\$_typeof_extraction_indexed\.fromisT\$applied$' \
  "fromisT typing keeps its isT premise" \
  '![T]: ({Type_$t}(T) => t({extraction_indexed.fromisT_$a1}(T), T))'

entails "$dump_dir/istrue.p" '^\$_inversion_extraction_indexed\.istrue$' \
  "istrue inversion correlates its premise and index, guarding neither" \
  '![B]: ({extraction_indexed.istrue_$a1}(B) => B = {Corelib.Init.Datatypes.true})'
entails "$dump_dir/fromtrue.p" '^\$_def_extraction_indexed\.fromtrue$' \
  "fromtrue returns true for its exact source binder" \
  '![B]: {extraction_indexed.fromtrue_$a1}(B) = {Corelib.Init.Datatypes.true}'
entails "$dump_dir/fromtrue.p" '^\$_typeof_extraction_indexed\.fromtrue\$applied$' \
  "fromtrue typing correlates its enum guard, premise, and result" \
  '![B]: (({Corelib.Init.Datatypes.bool_$t}(B) & {extraction_indexed.istrue_$a1}(B)) => {Corelib.Init.Datatypes.bool_$t}({extraction_indexed.fromtrue_$a1}(B)))'

entails "$dump_dir/jmeq_match.p" '^\$_def_extraction_indexed\.jmeq_match$' \
  "JMeq singleton match returns its exact source payload" \
  '![A,B,X,Y]: {extraction_indexed.jmeq_match_$a4}(A, B, X, Y) = X'
entails "$dump_dir/jmeq_match.p" '^\$_typeof_extraction_indexed\.jmeq_match\$applied$' \
  "JMeq typing correlates its types, payloads, premise, and result application" \
  '![A,B,X,Y]: (({Type_$t}(A) & {Type_$t}(B) & t(X, A) & t(Y, B) & {Stdlib.Logic.JMeq.JMeq_$a4}(A, X, B, Y)) => t({extraction_indexed.jmeq_match_$a4}(A, B, X, Y), A))'

# Corpus-wide shallowness gates for the covered constants.  WF-gated idiv
# definitions and explicit stdlib structural snapshots are checked separately.
forbid_pattern "covered extraction definitions do not mention erased packages" '^\$_def_extraction_deptypes\.(h|safe_pred|pval|beq|between|tag|vhead)[:$].*Corelib\.Init\.Specif\.(sig|sig2|exist|exist2|proj1_sig)'

# WF recursion: Program Fixpoint/Fix_sub idiv and the bare Fix/Fix_F fixtures
# expose only premised unfolding equations.  The erased b <> 0 premise is
# mandatory on the top-level link and on recursive/zero branches: each holds
# under it, and none holds without it.
idiv_case='{$_case_Corelib.Init.Specif.sumbool$1_$a3}'
idiv_le='{Corelib.Init.Peano.le_$a2}'
idiv_lt='{Corelib.Init.Peano.lt_$a2}'
idiv_left="{Corelib.Init.Specif.left_\$a2}($idiv_le(B, A), $idiv_lt(A, B))"
idiv_right="{Corelib.Init.Specif.right_\$a2}($idiv_le(B, A), $idiv_lt(A, B))"
idiv_nonzero='B != {Corelib.Init.Datatypes.O}'
# check_idiv NAME X Y RECURSIVE: the link and the two branch equations of the
# WF function NAME, whose arguments are X and Y, the variables A and B in some
# order, and whose case auxiliary takes the same arguments; its recursive
# branch is S applied to RECURSIVE.
check_idiv() {
  local name=$1 app="{extraction_deptypes.$1_\$a2}($2, $3)" rec=$4 premise
  local -a eqs=(
    "$app = $idiv_case($2, $3, {Stdlib.Arith.Compare_dec.le_lt_dec_\$a2}(B, A))"
    "p($idiv_le(B, A)) => $idiv_case($2, $3, $idiv_left) = {Corelib.Init.Datatypes.S_\$a1}($rec)"
    "p($idiv_lt(A, B)) => $idiv_case($2, $3, $idiv_right) = {Corelib.Init.Datatypes.O}")
  local -a held=() bare=()
  for premise in link "recursive branch" "zero branch"; do
    held+=("$name $premise holds under the b nonzero premise" "![A,B]: ($idiv_nonzero => (${eqs[0]}))")
    bare+=("$name $premise needs the b nonzero premise" "![A,B]: (${eqs[0]})")
    eqs=("${eqs[@]:1}")
  done
  entails "$dump_dir/$name.p" '^\$_(def_extraction_deptypes\.'"$name"'\$link$|case_)' "${held[@]}"
  not_entails "$dump_dir/$name.p" '^\$_(def_extraction_deptypes\.'"$name"'\$|case_)' "${bare[@]}"
}
# The Program Fixpoint recurses through idiv_func on a package whose
# proposition is a lifted lambda.
check_idiv idiv A B '{extraction_deptypes.idiv_func_$a1}({Corelib.Init.Specif.existT_$a4}({Corelib.Init.Datatypes.nat}, {$_lam_1_$a2}(A, B), {Corelib.Init.Nat.sub_$a2}(A, B), B))'
check_idiv idiv2 B A '{extraction_deptypes.idiv2_$a2}(B, {Corelib.Init.Nat.sub_$a2}(A, B))'
check_idiv idiv3 B A '{extraction_deptypes.idiv3_$a2}(B, {Corelib.Init.Nat.sub_$a2}(A, B))'
require_count_exact "Acc_rect emits one definition with an Acc premise" '^\$_def_Corelib\.Init\.Wf\.Acc_rect:.*=> @ \(\(\(Corelib\.Init\.Wf\.Acc @ 0_A\) @ 1_R\) @ 5_x\)' 1
acc_rect_line=$(get_unique_line "Acc_rect definition" '$_def_Corelib.Init.Wf.Acc_rect:')
require_text_count_exact "Acc_rect definition carries exactly one Acc premise" "$acc_rect_line" '=> @ (((Corelib.Init.Wf.Acc' 1

# -----------------------------------------------------------------------------
# Stdlib regression constants: structural snapshots enforced now.
# -----------------------------------------------------------------------------

entails "$dump_dir/Nat.add.p" '^\$_def_Corelib\.Init\.Nat\.add\$' \
  "Nat.add zero split equation" \
  '![M]: {Corelib.Init.Nat.add_$a2}({Corelib.Init.Datatypes.O}, M) = M' \
  "Nat.add successor split equation" \
  '![N,M]: {Corelib.Init.Nat.add_$a2}({Corelib.Init.Datatypes.S_$a1}(N), M) = {Corelib.Init.Datatypes.S_$a1}({Corelib.Init.Nat.add_$a2}(N, M))'
forbid_pattern "Nat.add split equations are guard/existential/disjunction free" '^\$_def_Corelib\.Init\.Nat\.add[$].*(\$HasType|\?\[|[|])'

entails "$dump_dir/app.p" '^\$_def_Corelib\.Init\.Datatypes\.app\$' \
  "List.app nil split equation" \
  '![A,M]: {Corelib.Init.Datatypes.app_$a3}(A, {Corelib.Init.Datatypes.nil_$a1}(A), M) = M' \
  "List.app cons split equation" \
  '![A,X,L,M]: {Corelib.Init.Datatypes.app_$a3}(A, {Corelib.Init.Datatypes.cons_$a3}(A, X, L), M) = {Corelib.Init.Datatypes.cons_$a3}(A, X, {Corelib.Init.Datatypes.app_$a3}(A, L, M))'

require_pattern "List.Forall has an inversion axiom" '^\$_inversion_Corelib\.Lists\.ListDef\.Forall:'
entails "$dump_dir/eq_rect.p" '^\$_def_Corelib\.Init\.Logic\.eq_rect$' \
  "eq_rect generic singleton equation is unconditional" \
  '![A,X,P,F,Y]: {Corelib.Init.Logic.eq_rect_$a5}(A, X, P, F, Y) = F'
require_pattern "eq_ind has a translated formula" '^Corelib\.Init\.Logic\.eq_ind:'
require_pattern "eq_ind_r has a translated formula" '^Corelib\.Init\.Logic\.eq_ind_r:'
forbid_pattern "eq_ind has no synthetic definition" '^\$_def_Corelib\.Init\.Logic\.eq_ind:'
forbid_pattern "eq_ind_r has no synthetic definition" '^\$_def_Corelib\.Init\.Logic\.eq_ind_r:'
require_pattern "proj1 has a translated formula" '^Corelib\.Init\.Logic\.proj1:'
require_pattern "Acc_rect has a type axiom" '^\$_typeof_Corelib\.Init\.Wf\.Acc_rect:'
require_count_at_least "Nat.eq_dec has a definition axiom" '^\$_def_Stdlib\.Arith\.PeanoNat\.Nat\.eq_dec:' 1

# Applied indexed reflect guards expand shallowly into the constructor tag at
# the exact proposition, the payload, and the residual index equation.  The
# residual index equations name Nat.eqb itself: the guard recognizes the
# occurrence under the same budgeted head normalization as the case path, so it
# does not unfold the boolean test into a lifted fixpoint copy that nothing
# relates back to the constant the rest of the problem speaks of.
nat_eqb_spec='{Stdlib.Arith.PeanoNat.Nat.eqb_spec_$a2}(X, Y)'
nat_eqb='{Corelib.Init.Nat.eqb_$a2}(X, Y)'
entails "$dump_dir/Nat.eqb_spec.p" '^\$_(typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eqb_spec\$applied$|prop_)' \
  "Nat.eqb_spec states its reflect tag, proposition, payload, and Nat.eqb result" \
  "![X,Y]: (({Corelib.Init.Datatypes.nat_\$t}(X) & {Corelib.Init.Datatypes.nat_\$t}(Y)) => ((?[P]: ($nat_eqb_spec = {Corelib.Init.Datatypes.ReflectT_\$a1}(P) & (p(P) <=> X = Y)) & X = Y & $nat_eqb = {Corelib.Init.Datatypes.true}) | (?[P]: ($nat_eqb_spec = {Corelib.Init.Datatypes.ReflectF_\$a1}(P) & (p(P) <=> X = Y)) & X != Y & $nat_eqb = {Corelib.Init.Datatypes.false})))"
nat_eqb_guard='{Corelib.Init.Datatypes.nat_$t}(X) & {Corelib.Init.Datatypes.nat_$t}(Y)'
not_entails "$dump_dir/Nat.eqb_spec.p" '^\$_(typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eqb_spec\$applied$|prop_)' \
  "Nat.eqb_spec keeps its ReflectF branch" \
  "![X,Y]: (($nat_eqb_guard) => ?[P]: $nat_eqb_spec = {Corelib.Init.Datatypes.ReflectT_\$a1}(P))" \
  "Nat.eqb_spec keeps its ReflectT branch" \
  "![X,Y]: (($nat_eqb_guard) => ?[P]: $nat_eqb_spec = {Corelib.Init.Datatypes.ReflectF_\$a1}(P))"
forbid_pattern "Nat.eqb_spec has no nominal reflect guard" '^\$_typeof_Stdlib\.Arith\.PeanoNat\.Nat\.eqb_spec(\$applied)?:.*\$HasType.*Corelib\.Init\.Datatypes\.reflect'

require_pattern "sumbool has an inversion axiom" '^\$_inversion_Corelib\.Init\.Specif\.sumbool:'
entails "$dump_dir/introT.p" '^Corelib\.ssr\.ssrbool\.introT$' \
  "introT states its guards by membership atoms and correlates its proposition and boolean in the result" \
  '![P,B,V]: (({Prop_$t}(P) & {Corelib.Init.Datatypes.bool_$t}(B) & {Corelib.Init.Datatypes.reflect_$t}(P, B, V) & p(P)) => {Corelib.Init.Datatypes.is_true_$a1}(B))'
not_entails "$dump_dir/introT.p" '^Corelib\.ssr\.ssrbool\.introT$' \
  "introT keeps its reflect guard" \
  '![P,B]: (({Prop_$t}(P) & {Corelib.Init.Datatypes.bool_$t}(B) & p(P)) => {Corelib.Init.Datatypes.is_true_$a1}(B))'
entails "$dump_dir/reflect.p" '^\$_member_' \
  "the reflect membership definition states both branches" \
  '![P,B,V]: (({Prop_$t}(P) & {Corelib.Init.Datatypes.bool_$t}(B)) => ({Corelib.Init.Datatypes.reflect_$t}(P, B, V) <=> ((V = {Corelib.Init.Datatypes.ReflectT_$a1}(P) & p(P) & B = {Corelib.Init.Datatypes.true}) | (V = {Corelib.Init.Datatypes.ReflectF_$a1}(P) & ~ p(P) & B = {Corelib.Init.Datatypes.false}))))'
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
# silently lose the membership definition of the refinement.  These checks read
# the printed output: a dump re-translates, so it would not see the memo state
# the tactic leaves behind.  Both goals state the same typing atom, and only the
# propositional one defines it, by its carrier and payload.
mapfile -t memo_goal_lines < <(lines_with_prefix '_HAMMER_GOAL: ' | canon_lines)
if [ "${#memo_goal_lines[@]}" -ne 2 ]; then
  fail "memo lifecycle goals (expected two translated goals; found ${#memo_goal_lines[@]})"
fi
[ "${memo_goal_lines[0]}" = "${memo_goal_lines[1]}" ] ||
  fail "memo_ref goals at an informative and a propositional parameter state the same formula"
memo_atom='@ ((extraction_transl.memo_ref @ Corelib.Init.Datatypes.nat) @ Hp))'
require_text "memo_ref goals state its plain typing atom" "${memo_goal_lines[0]}" "$memo_atom"
mapfile -t memo_member_lines < <(lines_with_prefix '$_member_' | grep -F -- "$memo_atom" | canon_lines | sort -u)
if [ "${#memo_member_lines[@]}" -ne 1 ]; then
  fail "memo_ref at a propositional parameter only has a membership definition (found ${#memo_member_lines[@]})"
fi
require_text "memo_ref membership definition states the carrier" "${memo_member_lines[0]}" '(($HasType @ var_1) @ Corelib.Init.Datatypes.nat)'
require_text "memo_ref membership definition states the payload" "${memo_member_lines[0]}" '(Hp @ var_1)'

printf 'extraction_transl assertions passed\n'
