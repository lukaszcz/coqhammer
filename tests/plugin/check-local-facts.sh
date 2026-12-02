#!/usr/bin/env bash
# The axiom names, with their dollar signs, are literal.
# shellcheck disable=SC2016
# Checks the output of local_facts.v ($1), the problems it dumps into the
# directory $2 and the decision log $3 it writes (COQHAMMER_STAGE_R_LOG).
# The output is split at the lines "local_facts: <part>" the file prints.
# The local fact of a hypothesis h of a family I is the record
# $_hinv_<h>$<I> of a dumped problem.
#
# With "clauses" and a directory, it reads instead the problem
# local-facts-clauses.p that local_facts_clauses.v dumps there, and counts
# the clauses E's clausifier makes of the local fact of h : fin (S n).
#
# Usage: check-local-facts.sh <output> <dump directory> <decision log>
#        check-local-facts.sh clauses <dump directory>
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
          eq-work-many-over eq-work-many-at eq-work-unfolding)
for problem in "${fixtures[@]}"; do
  echo "lf-$problem.p"
  facts "$problem"
done > "$scratch/pinned"
{ grep -P '^local_fact\t' "$log" || true; } | tr '\t' ' ' >> "$scratch/pinned"
diff -u "$here/local_facts.expected" "$scratch/pinned" >&2 ||
  fail "facts (differ from local_facts.expected up to fresh identifiers)"

# Off by default, before anything is translated.
out=$all
current=default
require_exact_line "the default of the switch" "Hammer LocalFacts" \
  "Hammer LocalFacts is off"

# The templates started, counted between the lines Hammer_spec_stats
# prints: none with the switch unset; one for each hypothesis of a family
# among the fixtures, and none for the global gfin; none for an assumption
# of no family, a local definition, an equality, a function, an index that
# is a type and a family whose inverse states nothing; one for each of
# lifted (nat -> nat) k, lifted (nat -> nat) 0, wq bool true k and the
# section variable hh in a goal, and none for hh in the diagnostic; then
# one for blk_mark 1 with its constructors visible, none for it
# blacklisted, whose inventory is incomplete, and one for each invariance
# dump; none with the work of fin (S n) under the work of its declarations,
# and one with the work at it, where the matches stop the template; one
# for each other dump at the bounds; none with the switch unset again; then
# the one of the dump with the switch set again, and one for each
# hypothesis of a family among the fixtures of the equalities.
counts=$(for part in default facts controls limits off equalities; do
           select_section "$all" "$marker" "$part"
           lines_with_prefix "covers="
         done | sed 's/^covers=0 hyp_templates=//' | tr '\n' ' ')
[ "$counts" = "0 0 0 33 0 0 4 10 0 1 9 0 1 24 " ] ||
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
# of the conjecture is an instance of, and none for the hypotheses of no
# family; and the default is the switch unset.  Where there is a fact the
# problem adds the fact alone, for fin at k with e : k = S m too, and for
# lifted (nat -> nat) 0 the typings of the arrow types of its template at
# nat -> nat.
current="whole problems"
added() {
  diff <(canonical_problem "$dump/lf-$1.p") \
       <(canonical_problem "$dump/lf-$2.p") |
    sed -n "s/^> fof('\\([^']*\\)'.*/\\1/p" | tr '\n' ' '
  diff <(canonical_problem "$dump/lf-$1.p") \
       <(canonical_problem "$dump/lf-$2.p") | grep -q '^<' &&
    echo "(and states less)" || true
}
for pair in default-finS:off-finS default-eq:off-eq \
            default-lifted:off-lifted off-lifted:lifted-on \
            off-noindex:noindex off-def-eq-fun:def-eq-fun \
            scope-off:scope-on off-wq:wq-on; do
  [ -z "$(added "${pair%:*}" "${pair#*:}")" ] ||
    fail "$current (lf-${pair#*:}.p adds $(added "${pair%:*}" "${pair#*:}"))"
done
grep -q "^fof('\$_arrow_" "$dump/lf-off-lifted.p" ||
  fail "$current (no lift in lf-off-lifted.p: the comparison checks nothing)"
grep -q "^fof('\$_link_" "$dump/lf-off-wq.p" ||
  fail "$current (no link in lf-off-wq.p: the comparison checks nothing)"
for pair in "off-finS:finS:\$_hinv_h\$$fin " \
            "off-finS:on-finS:\$_hinv_h\$$fin " \
            "off-eq:eq:\$_hinv_h\$$fin\$e " \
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

# The size and the clause estimate of the fact of h : fin (S n).
read -r size clauses < <(
  grep -P "^local_fact\th\t$(literal_pattern "$fin")\tfull\t" "$log" |
    head -n 1 | sed -E 's/.*size=([0-9]+)\tclauses=([0-9]+)$/\1 \2/')
echo "local facts: h : fin (S n) is of size $size, estimated $clauses clauses"

# The file sets every limit it changes back to its default.
require_spec_limits_restored "$all"

echo "local facts assertions passed"
