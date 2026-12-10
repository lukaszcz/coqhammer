#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the output of local_facts.v ($1), the problems it dumps into the
# directory $2 and the decision log $3 it writes (COQHAMMER_STAGE_R_LOG).
# The output is split at the lines "local_facts: <part>" the file prints.
# The local fact of a hypothesis h of a family I is the record
# $_hinv_<h>$<I> of a dumped problem.
#
# With "clauses", a directory and the output of local_facts_clauses.v, it
# reads instead the problem local-facts-clauses.p that local_facts_clauses.v
# dumps there, and counts the clauses E's clausifier makes of the local fact
# of h : fin (S n); E parses each problem local-facts-parse-<name>.p of a
# chain cut off, which it dumps there too.
#
# Usage: check-local-facts.sh <output> <dump directory> <decision log>
#        check-local-facts.sh clauses <dump directory> <output>
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
assert_context=local_facts
# shellcheck source=tests/plugin/transl-assert-lib.sh
. "$here/transl-assert-lib.sh"

fin=spec_defs.fin
fin_fact="fof('\$_hinv_h\$$fin', axiom, "

# The local facts of the problem lf-<name>.p, up to fresh identifiers, or
# "none".
facts() {
  local found
  found=$(grep -F "fof('\$_hinv_" "$dump/lf-$1.p" | canonical_ids line ||
            true)
  printf '%s\n' "${found:-none}"
}

if [ "$1" = clauses ]; then
  dump=$2
  make_scratch_dir
  grep -F "$fin_fact" "$dump/local-facts-clauses.p" > "$scratch/fact.p" ||
    fail "clauses (no local fact of h : fin (S n))"
  eprover --cnf --no-preprocessing "$scratch/fact.p" > "$scratch/fact.cnf" \
    2>&1 || true
  clauses=$(grep -c '^cnf(' "$scratch/fact.cnf" || true)
  echo "local facts: h : fin (S n) is $clauses clauses under E"
  [ "$clauses" -eq 2 ] ||
    fail "clauses (the fact of h : fin (S n) is $clauses clauses, not 2)"
  parsed=0
  for problem in "$dump"/local-facts-parse-*.p; do
    [ -e "$problem" ] || continue
    eprover --cnf --no-preprocessing "$problem" > /dev/null 2>&1 ||
      fail "parse (E does not accept $(basename "$problem"))"
    parsed=$((parsed + 1))
  done
  [ "$parsed" -eq 8 ] || fail "parse ($parsed problems of chains, not 8)"
  require_spec_limits_restored "$3"
  exit 0
fi

all=$1
dump=$2
log=$3
marker="local_facts: "
make_scratch_dir

# The facts of the fixtures and the decisions of the log, its fields
# separated by blanks, up to fresh identifiers, are local_facts.expected.
fixtures=(packet vec0 vecS ev2 dpair finS fin0 appf app3 eq tri two sixteen
          J J-computed module global noindex def-eq-fun type-index
          states-nothing scope-on lifted-on lifted0-on wq-on section-diag
          section blacklisted blk-visible pred16 nodecl pred256 guarded
          guarded-packet guarded-fin0 closure closure-packet closure-ev2
          work-decl-over work-decl-at work-over work-at size-over size-at
          cap-over cap-at factor-over factor-at survivors-at on-finS
          eq-after eq-sym eq-impl eq-clash eq-clash-none eq-fin0 eq-two
          eq-cycle eq-plus eq-hyps eq-params eq-params-residual dedup-eq
          dedup-ab dedup-ba dedup-data dedup-data-common eq-work-over
          eq-work-at eq-work-uncollected eq-work-unused eq-work-unused-at
          eq-work-many-over eq-work-many-at eq-work-unfolding ev4 ev5 ev-eq tw
          gw nd vec2 evn odd odd-evn evn-odd evl tw-layers2 ev4-layers1
          ev-eq-layers1 evl-layers1 ev4-work-root ev4-work-2 ev4-work-at
          ev4-size-2 ev4-size-at ev4-cap-2 ev4-cap-at evl-work-decl
          evl-work-2 evl-size-2 ev-eq2 pp ta-later ta-first ta-first-layers2
          ta-later-layers1 ql nl r2-eq ql-eq)
for problem in "${fixtures[@]}"; do
  echo "lf-$problem.p"
  facts "$problem"
done > "$scratch/pinned"
{ grep -P '^local_fact\t' "$log" || true; } | tr '\t' ' ' >> "$scratch/pinned"
diff -u "$here/local_facts.expected" "$scratch/pinned" >&2 ||
  fail "facts (differ from local_facts.expected up to fresh identifiers)"

# On by default, before anything is translated.
out=$all
current=default
require_exact_line "the default of the switch" "Hammer LocalFacts" \
  "Hammer LocalFacts is on"

# The templates started, counted between the lines Hammer_spec_stats
# prints: by default one for each hypothesis of a family, fin or lifted;
# one for each hypothesis of a family among the fixtures, and none for the
# global gfin; none for an assumption of no family, a local definition, an
# equality, a function, an index that is a type and a family whose inverse
# states nothing; one for each of
# lifted (nat -> nat) k, lifted (nat -> nat) 0, wq bool true k, Ptl z and
# the section variable hh in a goal, and none for hh in the diagnostic; then
# one for blk_mark 1 with its constructors visible, none for it
# blacklisted, whose inventory is incomplete, and one for each invariance
# dump; none with the work of fin (S n) under the work of its declarations,
# and one with the work at it, where the matches stop the template; one
# for each other dump at the bounds; none with the switch unset; then
# the one of the dump with the switch set again, and one for each
# hypothesis of a family among the fixtures of the equalities.  Among the
# chains: one for each of the last eight dumps of the equalities; one for
# each hypothesis of a family, and one for the sibling odd or evn of evn
# and odd, offered a layer at its entry, and of odl for evl, 21; one for
# each of the four with the layer budget, where no sibling is offered a
# layer; one for each of the seven of ev and the one of evl where the
# declarations of odl are refused; and two for each of the two of evl
# that start the template of odl and drop it.
counts=$(for part in default facts controls limits off equalities chains; do
           select_section "$all" "$marker" "$part"
           lines_with_prefix "covers="
         done | sed 's/^covers=0 hyp_templates=//' | tr '\n' ' ')
[ "$counts" = "0 3 0 33 0 0 5 10 0 1 9 0 1 24 8 21 4 8 4 " ] ||
  fail "stats (templates started: $counts)"

# Each fact is closed: every variable it names is bound by one of its
# quantifiers.
for problem in "${fixtures[@]}"; do
  current=lf-$problem
  while IFS= read -r fact; do
    bound=$(printf '%s\n' "$fact" | { grep -o '[!?]\[[^]]*\]' || true; } |
              tr -d '!?[]' | tr ',' '\n')
    for v in $(printf '%s\n' "$fact" | grep -o '\bV[A-Za-z0-9_]*' | sort -u)
    do
      printf '%s\n' "$bound" | grep -Fxq -- "$v" ||
        fail "$current (the variable $v of a fact is free)"
    done
  done < <(grep -F "fof('\$_hinv_" "$dump/lf-$problem.p" || true)
done

# The names of the facts of h' and x1 of fin and of m of a family of a
# module, a prime written ~q in the name of a record, and one fact for
# each of the two and the sixteen inhabitants of fin (S n), each its own.
current=names
for name in "\$_hinv_h~q\$$fin" "\$_hinv_x1\$$fin" \
            "\$_hinv_m\$local_facts.LfMod.lfam"; do
  grep -rFq "fof('$name', " "$dump" || fail "$current (no fact $name)"
done
for problem in two:2 sixteen:16; do
  file=$dump/lf-${problem%:*}.p
  [ "$(grep -c "^fof('\$_hinv_[^']*\$$(literal_pattern "$fin")', " \
         "$file")" -eq "${problem#*:}" ] ||
    fail "$current (not ${problem#*:} facts in $file)"
  grep -o "^fof('\$_hinv_[^\$']*" "$file" | sed "s/^fof('\$_hinv_//" |
    while IFS= read -r h; do
      c=c$(printf '%s\n' "$h" | sed "s/_/__/g; s/~q/_27/g")
      [ "$(grep -F "fof('\$_hinv_$h\$" "$file" |
             grep -o "(c[A-Za-z0-9_]* = " | sort -u)" = "($c = " ] ||
        fail "$current (the fact of $h in $file is not of $h alone)"
    done
done

# Only a registered hypothesis has a fact.  The globals gfin and
# gfin_opaque of fin 2 are in the problem whose hypothesis h of fin 2 has
# its fact, and have no fact and no line in the decision log.  The section
# variable hh of fin 3, which Hammer_dump_transl translates after
# hammer_transl registered it, has its typing there, no fact and no line in
# the decision log, and its fact in the dump of a goal, with the one line
# of hh in the log.
current=registration
for global in local_facts.gfin local_facts.gfin_opaque; do
  grep -Fq "fof('\$_typeof_$global', " "$dump/lf-global.p" ||
    fail "$current ($global is not in lf-global.p: the test checks nothing)"
  if grep -Fq "fof('\$_hinv_$global\$" "$dump/lf-global.p" ||
       grep -Fq "$(printf 'local_fact\t%s\t' "$global")" "$log"; then
    fail "$current (the global $global has a fact or a decision)"
  fi
done
grep -Fq "fof('\$_typeof_hh', " "$dump/lf-section-diag.p" ||
  fail "$current (hh is not in lf-section-diag.p: the test checks nothing)"
[ "$(facts section-diag)" = none ] ||
  fail "$current (the section variable hh has a fact in a diagnostic)"
grep -Fq "fof('\$_hinv_hh\$$fin', " "$dump/lf-section.p" ||
  fail "$current (the section variable hh has no fact in a goal)"
[ "$(grep -cF "$(printf 'local_fact\thh\t')" "$log")" -eq 1 ] ||
  fail "$current (hh has a decision in the diagnostic)"

# fin 0: $false, the guards omitted and stated.
for problem in fin0 guarded-fin0; do
  [ "$(facts "$problem")" = \
      "fof('\$_hinv_x\$$fin', axiom, p(c_24False))." ] ||
    fail "lf-$problem (the fact of x : fin 0 is not \$false)"
done

# Invariance: the fact of h : fin (S n) is the same at 16 and 256
# predictions, with fin among the predictions and without, with the guards
# omitted, stated and closed; the fact of packet the same with the guards
# omitted and stated, and under Hammer ClosureGuards, where a proposition
# is the atom p of its term in the whole problem, its proposition P i the
# atom p(P(i)).
current=invariance
select_section "$all" "$marker" invariance
# The predictions are the lines of the section that list names, separated
# by ", ".
mapfile -t predictions < <(grep -F ', ' "$out" || true)
[ "${#predictions[@]}" -eq 2 ] &&
  [[ ", ${predictions[0]}," == *", $fin,"* ]] &&
  [[ ", ${predictions[1]}," != *", $fin,"* ]] ||
  fail "$current (fin is not among the first predictions alone)"
for problem in pred16 nodecl pred256 guarded closure on-finS; do
  [ "$(facts "$problem")" = "$(facts finS)" ] ||
    fail "$current (the fact of fin (S n) in lf-$problem.p)"
done
[ "$(facts guarded-packet)" = "$(facts packet)" ] ||
  fail "$current (the fact of packet with the guards stated)"
[ "$(facts closure-packet)" = \
    "$(facts packet | sed 's/cspec__defs_2eP___24a1(ci)/p(&)/')" ] ||
  fail "$current (the fact of packet with the guards closed)"
grep -Fq "conjecture, p(cspec__defs_2eP___24a1(ci)))." \
  "$dump/lf-closure-packet.p" ||
  fail "$current (P i is no atom p in the closed problem)"

# The whole problem with the switch set is the one with it unset, up to
# fresh identifiers, where there is no fact: the template of lifted
# (nat -> nat) k with its lifts
# of nat -> nat, of wq bool true k with its lift of a function that a lift
# of the conjecture is an instance of, of Ptl z with its lift of
# fun _ => nat, which the generic inverse of Ptl lifts again, linked to the
# closed lift of fun _ => nat, of Psel at a match on sel with its arrow
# type at a match on sel, and none for the hypotheses of no family; and
# the default is the switch set.  So is the problem of rt_arrow that
# Hammer_dump_transl writes after the dump of Psel, which keeps its
# translation state: with the switch unset it states no theory of sel, and
# with the switch set the dropped template adds none.  Where there is a
# fact the problem adds the fact alone, for fin at k with e : k = S m too,
# and for lifted (nat -> nat) 0 the typings of the arrow types of its
# template at nat -> nat.
current="whole problems"
added() {
  local changes
  changes=$(diff <(canonical_problem "$dump/lf-$1.p") \
                 <(canonical_problem "$dump/lf-$2.p") || true)
  printf '%s\n' "$changes" |
    sed -n "s/^> fof('\\([^']*\\)'.*/\\1/p" | tr '\n' ' '
  if printf '%s\n' "$changes" | grep -q '^<'; then
    echo "(and states less)"
  fi
}
for pair in finS:default-finS eq:default-eq \
            off-lifted:default-lifted off-lifted:lifted-on \
            off-noindex:noindex off-def-eq-fun:def-eq-fun \
            scope-off:scope-on off-wq:wq-on off-ptl:ptl-on \
            off-psel:psel-on off-psel-diag:psel-on-diag; do
  [ -z "$(added "${pair%:*}" "${pair#*:}")" ] ||
    fail "$current (lf-${pair#*:}.p adds $(added "${pair%:*}" "${pair#*:}"))"
done
grep -q "^fof('\$_arrow_" "$dump/lf-off-lifted.p" ||
  fail "$current (no lift in lf-off-lifted.p: the comparison checks nothing)"
grep -q "^fof('\$_link_" "$dump/lf-off-wq.p" ||
  fail "$current (no link in lf-off-wq.p: the comparison checks nothing)"
ptl_lam=$(grep -F "fof('\$_inversion_local_facts.Ptl', " "$dump/lf-off-ptl.p" |
            grep -o 'c_24__lam__[0-9]*' | sort -u || true)
[ -n "$ptl_lam" ] &&
  grep -q "^fof('\$_link_[0-9]*', axiom, .*(${ptl_lam}___24a1(" \
    "$dump/lf-off-ptl.p" ||
  fail "$current (no link of the lift of the inverse of Ptl in lf-off-ptl.p)"
grep -q "^fof('local_facts\.rt_arrow', " "$dump/lf-off-psel-diag.p" &&
  ! grep -q "^fof('\$_inversion_local_facts\.sel', " \
    "$dump/lf-off-psel-diag.p" ||
  fail "$current (lf-off-psel-diag.p: no rt_arrow, or the theory of sel)"
for pair in "off-finS:finS:\$_hinv_h\$$fin " \
            "off-finS:on-finS:\$_hinv_h\$$fin " \
            "off-finS:default-finS:\$_hinv_h\$$fin " \
            "off-eq:eq:\$_hinv_h\$$fin\$e " \
            "off-eq:default-eq:\$_hinv_h\$$fin\$e " \
            "off-packet:packet:\$_hinv_h\$spec_defs.packet " \
            "off-tri:tri:\$_hinv_h\$local_facts.tri " \
            "off-lifted0:lifted0-on:\$_arrow_#1 \$_arrow_#1 \$_arrow_#1 \
\$_hinv_h\$local_facts.lifted "; do
  IFS=: read -r off on want <<< "$pair"
  [ "$(added "$off" "$on")" = "$want" ] ||
    fail "$current (lf-$on.p adds $(added "$off" "$on"); expected $want)"
done
# The fact of lifted (nat -> nat) 0 keeps the whole template: the arrow
# typings it adds include that of bool -> nat -> nat, the type of the field
# of ls, which the fact eliminates.
datatypes=cCorelib_2eInit_2eDatatypes_2e
ls_field="c_24__arrow___24t(${datatypes}bool,c_24__arrow___24a2("
ls_field+="${datatypes}nat,${datatypes}nat),"
arrows_with_ls_field() {
  { grep "^fof('\$_arrow_" "$dump/lf-$1.p" || true; } | grep -cF "$ls_field"
}
[ "$(arrows_with_ls_field off-lifted0)" -eq 0 ] &&
  [ "$(arrows_with_ls_field lifted0-on)" -eq 1 ] ||
  fail "$current (lf-lifted0-on.p adds no typing of the field of ls)"

# The equalities that a fact consulted are in its name, sorted: e alone
# where e is consulted only in the trial of the constructor that clashes,
# e and e2 where both identify the parameters of mkTp, and the first of
# two equalities for one constant.  The side 0 + a of e is as written, the
# term add(O, a), in the fact that keeps the equation of the constructors.
current=equalities
for want in "eq-clash:\$_hinv_h\$local_facts.clp\$e" \
            "eq-params:\$_hinv_h\$local_facts.Qp\$e\$e2" \
            "eq-params-residual:\$_hinv_h\$local_facts.Qp\$e" \
            "eq-two:\$_hinv_h\$$fin\$e1"; do
  [ "$(grep -cF "fof('${want#*:}', " "$dump/lf-${want%%:*}.p")" -eq 1 ] ||
    fail "$current (no fact ${want#*:} in lf-${want%%:*}.p)"
done
add_O_a="cCorelib_2eInit_2eNat_2eadd___24a2(cCorelib_2eInit_2eDatatypes_2eO,ca)"
grep -F "fof('\$_hinv_h\$local_facts.Qp\$e', " \
  "$dump/lf-eq-params-residual.p" | grep -Fq "mkTp___24a2($add_O_a," ||
  fail "$current (0 + a is not add(O, a) in the fact of h : Qp a t)"

# The repeated facts of proof hypotheses: one fact in each problem of two
# hypotheses of ev 2, or of ev 2 and of ev k with k = 2, that of the
# outermost hypothesis whatever the order of the names; both facts of the
# two hypotheses of fin (S n), and both of the two of tri (S n), the same
# formula P n.  The provenance sidecar of each problem
# names the formulas of the problem, and no other, and is bound to its
# bytes.
current=repeated
for want in "dedup-eq:h1" "dedup-ab:ha" "dedup-ba:hb"; do
  file=$dump/lf-${want%:*}.p
  [ "$(grep -c "^fof('\$_hinv_" "$file")" -eq 1 ] &&
    grep -Fq "fof('\$_hinv_${want#*:}\$spec_defs.ev', " "$file" ||
    fail "$current (lf-${want%:*}.p states not the fact of ${want#*:} alone)"
done
for problem in dedup-data dedup-data-common; do
  [ "$(grep -c "^fof('[$]_hinv_h[ab][$]" "$dump/lf-$problem.p")" -eq 2 ] ||
    fail "$current (lf-$problem.p states not the two facts of ha and hb)"
done
for problem in dedup-eq dedup-ab dedup-ba dedup-data dedup-data-common; do
  file=$dump/lf-$problem.p
  diff <(sed -n "s/^[a-z]*('\([^']*\)', .*/\1/p" "$file" | sort) \
       <(tail -n +2 "$file.prov" | cut -f 1 | sort) >&2 &&
    [ "$(head -n 1 "$file.prov")" = \
        "# sha256 $(sha256sum "$file" | cut -d ' ' -f 1)" ] ||
    fail "$current (lf-$problem.p and its provenance sidecar disagree)"
done

# The chains.  The fact of h : ev (S (S (S (S n)))) states ev(S(S(n)))
# and ev(n), of h : ev 5 is $false; of the hypothesis of ev at S (S k) with
# e : k = S (S m) it is named after e, which its second layer consulted,
# and not with one layer.  The equation of the second layer of v : vec A
# (S (S k)) is of the witness of the first, its field.  The facts of h :
# evn (S (S k)) and g : odd (S k) are the same alone and together, in
# either order.
current=chains
ev=cspec__defs_2eev___24a1
S=cCorelib_2eInit_2eDatatypes_2eS___24a1
grep -F "fof('\$_hinv_h\$spec_defs.ev', " "$dump/lf-ev4.p" |
  grep -Fq "$ev($S($S(cn))) & $ev(cn)" ||
  fail "$current (the fact of ev at S (S (S (S n))) is not of two layers)"
[ "$(facts ev5)" = "fof('\$_hinv_h\$spec_defs.ev', axiom, p(c_24False))." ] ||
  fail "$current (the fact of h : ev 5 is not \$false)"
grep -Fq "fof('\$_hinv_h\$spec_defs.ev\$e', " "$dump/lf-ev-eq.p" &&
  grep -Fq "fof('\$_hinv_h\$spec_defs.ev', " "$dump/lf-ev-eq-layers1.p" ||
  fail "$current (e is not in the name of the fact of two layers alone)"
field=$(grep -F "fof('\$_hinv_v\$spec_defs.vec', " "$dump/lf-vec2.p" |
          grep -o "vcons___24a4(cA,$S(ck),[^,]*,[^)]*)" |
          sed 's/.*,//; s/)$//')
grep -F "fof('\$_hinv_v\$spec_defs.vec', " "$dump/lf-vec2.p" |
  grep -Fq "($field = cspec__defs_2evcons___24a4(cA,ck," ||
  fail "$current (the subject of the second layer of vec is not ${field:-?})"
fact_of() {
  grep -F "fof('\$_hinv_$1\$" "$dump/lf-$2.p" | canonical_ids line
}
for want in h:evn g:odd; do
  for problem in odd-evn evn-odd; do
    [ "$(fact_of "${want%:*}" "$problem")" = \
        "$(fact_of "${want%:*}" "${want#*:}")" ] ||
      fail "$current (the fact of ${want%:*} in lf-$problem.p)"
  done
done

# The descent is measured at the unfolding by the equalities: with
# e1 : k = S (S m) and e2 : m = S (S p), the fact of h : ev (S (S k))
# reaches ev(p), named after both.  A layer leaves out what the layers
# above it state: the fact of h : pp True (S (S (S (S n)))) states
# p(True) once, for its two layers.
grep -F "fof('\$_hinv_h\$spec_defs.ev\$e1\$e2', " "$dump/lf-ev-eq2.p" |
  grep -Fq "$ev(ck) & ($ev(cm) & $ev(cp))" ||
  fail "$current (the fact of ev at S (S k) does not reach ev(p))"
pp_fact=$(grep -F "fof('\$_hinv_h\$chain_defs.pp', " "$dump/lf-pp.p")
[ "$(printf '%s\n' "$pp_fact" | grep -o 'p(c_24True)' | wc -l)" -eq 1 ] &&
  printf '%s\n' "$pp_fact" | grep -Fq "pp___24a2(c_24True,cn)" ||
  fail "$current (the fact of pp does not state p(True) once, of two layers)"

# The templates of tb and tc, the other families of the block of ta, are
# kept as a prefix of the order they were built in, each recognized by the
# typing its template lifts, of bool -> A and of nat -> A at
# A := nat -> nat.  At S x and S (S y) the template of tb, whose layer
# attaches nothing, is kept with that of tc, built after it; at S (S x) and
# S y that of tc, whose layer attaches nothing, is dropped, and the problem
# is that of the layer budget at 2, where it is not built.
current=siblings
lifted_at() {
  local nat=cCorelib_2eInit_2eDatatypes_2enat
  grep "^fof('[\$]_arrow_" "$dump/lf-$2.p" |
    grep -Fc "(c_24__arrow___24t($1,c_24__arrow___24a2($nat,$nat),V" || true
}
bool_arrow=cCorelib_2eInit_2eDatatypes_2ebool
nat_arrow=cCorelib_2eInit_2eDatatypes_2enat
for want in ta-later:1:1 ta-later-layers1:0:0 ta-first:1:0; do
  problem=${want%%:*}
  counts="$(lifted_at "$bool_arrow" "$problem"):$(lifted_at "$nat_arrow" \
            "$problem")"
  [ "$counts" = "${want#*:}" ] ||
    fail "$current (lf-$problem.p lifts bool -> A and nat -> A $counts times)"
done
[ -z "$(added ta-first-layers2 ta-first)" ] ||
  fail "$current (lf-ta-first.p adds $(added ta-first-layers2 ta-first))"

# The parameters of a recursive field are compared with those of the
# hypothesis up to bound names: the fact of ql at fun y => y > 0 has two
# layers, and that of nl, whose field changes the parameter, one.  An
# equality put for a parameter is an atom of the clause estimate: the fact
# of r2 nat eq l nil is l = nil, and that of ql nat (eq 0) (n :: nil)
# states 0 = n as the atom of =.
current=parameters
for want in ql:2 nl:1; do
  family=${want%:*}
  layers=$(grep -F "fof('\$_hinv_h\$local_facts.$family', " \
             "$dump/lf-$family.p" |
             grep -o "local__facts_2e${family}___24a" | wc -l)
  [ "$layers" -eq "${want#*:}" ] ||
    fail "$current (the fact of $family is of $layers layers)"
done
nat=cCorelib_2eInit_2eDatatypes_2enat
[ "$(facts r2-eq)" = "fof('\$_hinv_h\$local_facts.r2', axiom, \
(cl = cCorelib_2eInit_2eDatatypes_2enil___24a1($nat)))." ] ||
  fail "$current (the fact of h : r2 nat eq l nil is not l = nil)"
grep -F "fof('\$_hinv_h\$local_facts.ql', " "$dump/lf-ql-eq.p" |
  grep -Fq "c_3d___24a3($nat,cCorelib_2eInit_2eDatatypes_2eO,cn)" ||
  fail "$current (the fact of h : ql nat (eq 0) (n :: nil) lacks 0 = n)"

# A layer the budget or a bound cuts off leaves nothing: the problem of a
# fact cut at its second layer is that of one layer, the lift of the
# template of odl, which the fact of two layers of evl adds, included; the
# problem with the first layer refused is that with the switch unset.
current=cutoffs
for pair in ev4-layers1:ev4-work-2 ev4-layers1:ev4-size-2 \
            ev4-layers1:ev4-cap-2 evl-layers1:evl-work-decl \
            evl-layers1:evl-work-2 evl-layers1:evl-size-2 \
            off-ev4:ev4-work-root; do
  [ -z "$(added "${pair%:*}" "${pair#*:}")" ] ||
    fail "$current (lf-${pair#*:}.p adds $(added "${pair%:*}" "${pair#*:}"))"
done
[ "$(added evl-layers1 evl)" = \
    "\$_arrow_#1 \$_hinv_h\$chain_defs.evl (and states less)" ] ||
  fail "$current (lf-evl.p adds $(added evl-layers1 evl))"

# The size and the clause estimate of the fact of h : fin (S n).
read -r size clauses < <(
  grep -P "^local_fact\th\t$(literal_pattern "$fin")\tfull\t" "$log" |
    head -n 1 |
    sed -E 's/.*size=([0-9]+)\tclauses=([0-9]+)\tlayers=1$/\1 \2/')
echo "local facts: h : fin (S n) is of size $size, estimated $clauses clauses"

# The file sets every limit it changes back to its default.
require_spec_limits_restored "$all"

echo "local facts assertions passed"
