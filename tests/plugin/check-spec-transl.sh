#!/bin/bash
# Asserts on the outputs spec_transl.v writes to spec_transl.d/.  Each row
# names an output, which must not be empty, + (some line matches) or - (no
# line matches), and an extended regular expression in which %D, %M and %N
# stand for the module prefixes spec_defs., spec_transl. and
# Corelib.Init.Datatypes.
set -eu
dir=${1:-spec_transl.d}
status=0

while read -r file sign regex; do
  case "$file" in ''|'#'*) continue ;; esac
  regex=${regex//%D/spec_defs\\.}
  regex=${regex//%M/spec_transl\\.}
  regex=${regex//%N/Corelib\\.Init\\.Datatypes\\.}
  if [ ! -s "$dir/$file" ]; then
    echo "spec_transl assertion FAILED: $file is missing or empty" >&2
    status=1; continue
  fi
  if grep -Eq -- "$regex" "$dir/$file"; then found=+; else found=-; fi
  if [ "$found" != "$sign" ]; then
    echo "spec_transl assertion FAILED: $file $sign $regex" >&2
    status=1
  fi
done <<'EOF'
# InversionGuardOmission: the inverse of ev has the bare ev premise, and the
# typing guard of the index when unset.
d_ev.out + ^\$_inversion_%Dev: !\[[^]]*\]: \(\(\(=> @ \(%Dev @
guards_ev.out + ^\$_inversion_%Dev: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Nnat\)\) @ \(\(=> @ \(%Dev @
# ClosureGuards: each universal of the inverse of vec is guarded by its type.
d_vec.out - ^\$_inversion_%Dvec: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ Type\)\) @ !\[
closure_vec.out + ^\$_inversion_%Dvec: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ Type\)\) @ !\[
# InversionSimplification: the index equal to a constructor argument is
# substituted instead of being bound by an existential.
d_tagged.out - ^\$_inversion_%Mtagged: .*\?\[
unsimpl_tagged.out + ^\$_inversion_%Mtagged: .*\?\[
# An alternative of an inverse without index equations is its conjuncts,
# with no trivial conjunct.
d_lk.out - ^\$_inversion_%Mlk: .*\$True
# AppliedTyping: a function has a typing axiom for its applications.
d_S.out + ^\$_typeof_%NS\$applied:
unapplied_S.out + ^\$_typeof_%NS:
unapplied_S.out - ^\$_typeof_%NS\$applied:
facts.p + ^fof\('\$_typeof_g\$applied', axiom,
noapplied.p - ^fof\('\$_typeof_g\$applied', axiom,
# Unset, a type with erasable content has its membership and its applied
# typing conjoined under the one typing axiom.
unapplied_fb.out + ^\$_typeof_%Mfb: \(\(& @ \(\(\$HasType @ %Mfb\) @ .*\)\) @ !\[[^]]*\]: .*\(\$HasType @ \(%Mfb @ [^)]*\)\) @ %Nbool\)
# MutualFixpoints: the equations of even call the global odd, whose
# equations the problem of even states, and a fresh copy of odd when unset.
d_even.out + ^\$_def_%Meven\$S: .* = \(%Modd @
unmutual_even.out + ^\$_def_%Meven\$S: .* = \(\$_fix_[^ ]*odd @
even.p + ^fof\('\$_def_%Modd\$S',
# IndexTerms: a computed constructor index stays a term.
d_app3.out + ^\$_inversion_%Mapp3: .* = \(%NS @ \(\(Corelib\.Init\.Nat\.add @
unindexed_app3.out + ^\$_inversion_%Mapp3: .* = \(%NS @ \(\(\(\$_fix_[^ ]* @
unindexed_app3.out - ^\$_inversion_%Mapp3: .* = \(%NS @ \(\(Corelib\.Init\.Nat\.add @
# The guards at an enumeration are the membership atom of its type, whose
# definition states its constructors with no trivial conjunct.
d_fc_ax.out + ^%Mfc_ax: !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Mcodes\)\) @ !\[[^]]*\]: \(\(\(=> @ \(\(\$HasType @ [^)]*\) @ %Mcodes\)\)
d_fc_ax.out + ^\$_member_[^:]*: !\[[^]]*\]: \(\(\(<=> @ \(\(\$HasType @ [^)]*\) @ %Mcodes\)\) @ \(\([|] @ \([^ ]* = %MCode0\)\)
d_fc_ax.out - ^\$_member_.*\$True
# A type that occurs as a term has the membership definition of its instance.
d_q_bool.out + ^\$_member_[^:]*: !\[[^]]*\]: \(\(\(<=> @ \(\(\$HasType @ [^)]*\) @ %Nbool\)\) @ \(\([|] @
d_q_empty.out + ^\$_member_[^:]*: !\[[^]]*\]: \(\(\(<=> @ \(\(\$HasType @ [^)]*\) @ %NEmpty_set\)\) @ \$False\)\)$
# A type converted to propositions lifted at each occurrence has none: no
# guard can share its instance.
d_q_dec.out + ^%Mq_dec: .*Corelib\.Init\.Specif\.sumbool
d_q_dec.out - ^\$_member_
# PredicatePatternRules: the inversion of ev at 1 and at S (S n).
d_ev.out - ^\$_inversion_%Dev\$
rules_ev.out + ^\$_inversion_%Dev\$[0-9]+: \(~ @ \(%Dev @ \(%NS @ %NO\)\)\)$
rules_ev.out + ^\$_inversion_%Dev\$[0-9]+: !\[[^]]*\]: \(\(\(=> @ \(%Dev @ \(%NS @ \(%NS @ [^)]*\)\)\)\) @ .*\(%Dev @ [^)]*\)\)\)\)$
# A split whose constructor term keeps a proof parameter, jc refl0 against
# jc eq_refl, is not made: at_refl has its inverse and no rule.
rules_at_refl.out + ^\$_inversion_%Mat_refl:
rules_at_refl.out - ^\$_inversion_%Mat_refl\$
# The declared type of huge2 is over the work of a split below the first:
# huge has the rule at S x and none deeper.
rules_huge.out + ^\$_inversion_%Mhuge\$[0-9]+: !\[[^]]*\]: \(\(\(=> @ \(%Mhuge @ \(%NS @ var_[^ ()]*\)\)\)
rules_huge.out - ^\$_inversion_%Mhuge\$[0-9]+: .*\(%Mhuge @ \(%NS @ \(%NS @
# DataPatternRules: the inversion of vec at 0 and of fin at 0.
d_vec.out - ^\$_inversion_%Dvec\$
drules_vec.out + ^\$_inversion_%Dvec\$[0-9]+: .*\(%Dvec @ [^)]*\) @ %NO\)\)\) @ \([^ ]* = \(%Dvnil @
drules_fin.out + ^\$_inversion_%Dfin\$[0-9]+: !\[[^]]*\]: \(\(~ @ \(\(\$HasType @ [^)]*\) @ \(%Dfin @ %NO\)\)\)\)$
# LocalFacts: the inversion of a hypothesis, ev n from ev (S (S n)), False
# from fin 0, and the cases of fin k from k = S m.
facts.p + ^fof\('\$_hinv_h[^']*', axiom, cspec__defs_2eev___24a1\(cn\)\)\.$
facts.p + ^fof\('\$_hinv_x[^']*', axiom, p\(c_24False\)\)\.$
facts.p + ^fof\('\$_hinv_y[^']*', axiom, \(\(cy = cspec__defs_2eF1___24a1\(cm\)\) [|]
nofacts.p - ^fof\('\$_hinv_
# The proof index of tyidx R p 0 leaves the recursive entry of ti1 with no
# layer: t states its fact.
tyidx.p + ^fof\('\$_hinv_t[^']*', axiom,
# The declarations of huge are over the work of a local fact: h states none,
# g its own.
huge.p - ^fof\('\$_hinv_h
huge.p + ^fof\('\$_hinv_g
# The facts of h1 and h2 are the same but for their bound variables: only
# the first is stated.
repeated.p + ^fof\('\$_hinv_h1[^']*', axiom, \?\[
repeated.p - ^fof\('\$_hinv_h2
# A family with eight or more constructors has constructor codes.
d_codes.out + ^\$_ctor_code_%Mcodes\$%MCode9:
# A proof at an index whose type is a match returning Type: the inverse of
# mixed is stated.
d_mixed.out + ^\$_inversion_%Mmixed:
# A family whose arity is a definition outside the known ones.
sj.p + ^fof\('_HAMMER_GOAL', conjecture,
# A type that reaches itself through the variable of a let: the guard of the
# conjecture is its membership atom, whose definition is recursive.
lt.p + ^fof\('_HAMMER_GOAL', conjecture, !\[[^]]*\]:\(cspec__transl_2eLt___24t\(
lt.p + ^fof\('\$_member_[^']*', axiom, !\[[^]]*\]:\(cspec__transl_2eLt___24t\([^)]*\) <=> .*cspec__transl_2eLt___24t\(
# A family that meets itself at a growing parameter: the typing of gr is the
# membership atom of Grow 0, whose definition speaks of Grow 1.
gr.p + ^fof\('\$_typeof_%Mgr', axiom, cspec__transl_2eGrow___24t\(cCorelib_2eInit_2eDatatypes_2eO,
gr.p + ^fof\('\$_member_[^']*', axiom, !\[[^]]*\]:\(cspec__transl_2eGrow___24t\(cCorelib_2eInit_2eDatatypes_2eO,[^)]*\) <=> .*cspec__transl_2eGrow___24t\(cCorelib_2eInit_2eDatatypes_2eS___24a1\(cCorelib_2eInit_2eDatatypes_2eO\),
# The definition of an instance states the definition of the enumeration its
# payload mentions.
wr_nat.p + ^fof\('\$_member_[^']*', axiom, !\[[^]]*\]:\(cspec__transl_2eWr___24t\(
wr_nat.p + ^fof\('\$_member_[^']*', axiom, !\[[^]]*\]:\(cspec__transl_2ecodes___24t\(
# ClosureGuards: the proof in the equation of kx_n at kx1 is guarded by its
# proposition, an existential.
closure_kx_n.p + ^fof\('\$_def_%Mkx_n\$kx1', axiom, .*\]:\(\?\[
# The lift of nat -> Hf, built in the definition of Hf, states the atom of
# Hf, so the definition comes with the lift where it is reused.
sc_after.p + ^fof\('\$_member_[^']*', axiom, !\[[^]]*\]:\(cspec__transl_2eHf___24t\([^)]*\) <=>
EOF

# The two guards at codes share one definition.
if [ "$(grep -c '^\$_member_' "$dir/d_fc_ax.out")" != 1 ]; then
  echo "spec_transl assertion FAILED: d_fc_ax.out states other than one membership definition" >&2
  status=1
fi

# Whether the lines that contain $1 are in $2 and the same in $3, up to the
# numbering of fresh names.
lines() { grep -F "$1" "$dir/$2" | sed 's/[0-9][0-9]*/N/g'; }
same() { [ -n "$(lines "$1" "$2")" ] && [ "$(lines "$1" "$2")" = "$(lines "$1" "$3")" ]; }

# The rules of ev are the same with 16 and with 128 selected premises.
if ! same "fof('\$_inversion_spec_defs.ev" rules16.p rules128.p; then
  echo "spec_transl assertion FAILED: the rules of ev depend on the premises" >&2
  status=1
fi

# The guard of sc_ax and the definition of Sc are stated the same way whether
# or not the lift in the carrier guard of Sc was built before.
if ! same "cspec__transl_2eSc___24t(" sc_fresh.p sc_after.p; then
  echo "spec_transl assertion FAILED: the guard of sc_ax depends on the lifts built before" >&2
  status=1
fi
exit $status
