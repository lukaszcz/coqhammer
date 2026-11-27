#!/usr/bin/env bash
# curate-consistency-lemmas.sh with stub provers: the rows it reports for
# satisfiable, refutable, unanswered and absent lemmas, --against, --refuters
# and --keep, and its errors for refuters it cannot run, for problems it cannot
# rewrite and for prover targets that left no output.
set -euo pipefail

eval_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
curate="$eval_dir/tools/curate-consistency-lemmas.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/curate-lemmas-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() {
  echo "test_curate_consistency_lemmas: $*" >&2
  exit 1
}

# Stub provers on a PATH of their own, so that no installed prover answers.
# Each answers what the problem's comment "% PROVER: ANSWER" says, E prover and
# Vampire as an SZS status, the SMT refuters as a bare word, and prints no
# answer when the problem has no such comment.  E prover, whose selection
# keeps no axiom of a false-conjecture problem, answers only a problem with no
# axiom, in which it searches every hypothesis.  Each call is logged in
# $prover_calls.
bin="$tmp/bin"
mkdir -p "$bin"
prover_calls="$tmp/prover-calls"
stub_prover() {
  local prover="$1" format="$2"
  cat > "$bin/$prover" <<EOF
#!/usr/bin/env bash
echo $prover >> "$prover_calls"
problem=\${*: -1}
problem=\${problem#-file:}
echo "% noise"
[ $prover != eprover ] || ! grep -q ', axiom,' "\$problem" || exit 0
answer=\$(sed -n 's/^% $prover: //p' "\$problem")
[ -z "\$answer" ] || printf '$format\\n' "\$answer"
EOF
}
stub_prover eprover '%% SZS status %s'
stub_prover vampire '%% SZS status %s for problem'
stub_prover z3_tptp '%s'
stub_prover cvc4 '%s'
cat > "$bin/htimeout" <<'EOF'
#!/usr/bin/env bash
shift
exec "$@"
EOF
chmod +x "$bin"/*
stub_path="$bin:/usr/bin:/bin"

problems="$tmp/problems"
mkdir -p "$problems"
# Write the problem NAME with the stub answers given as PROVER:ANSWER.
problem() {
  local name="$1" answer
  shift
  {
    for answer in "$@"; do
      echo "% ${answer%%:*}: ${answer#*:}"
    done
    echo "fof(a, axiom, p)."
    echo "fof(c, conjecture, q)."
  } > "$problems/$name.p"
}
problem sat eprover:Satisfiable vampire:Satisfiable z3_tptp:unsat cvc4:unknown
problem vacuous eprover:ContradictoryAxioms vampire:ContradictoryAxioms \
  z3_tptp:unknown cvc4:unknown
problem unlisted eprover:Satisfiable vampire:Satisfiable
# KEEP needs E prover and Vampire both to answer (counter)satisfiable: an
# inconclusive status or no answer from either one is NORESULT, whatever the
# refuters say.
problem vampire_timeout eprover:Satisfiable vampire:Timeout
problem e_silent vampire:CounterSatisfiable
problem vampire_silent eprover:Satisfiable z3_tptp:sat cvc4:unknown

# The sha256 of the rewritten problem NAME, which loses its final newline to
# the rewrite of the conjecture.
rewritten_hash() {
  # shellcheck disable=SC2016
  printf %s "$(sed 's/conjecture, q)/conjecture, $false)/' "$problems/$1.p")" |
    sha256sum | awk '{ print $1 }'
}

old_list="$tmp/consistency-lemmas.txt"
cat > "$old_list" <<'EOF'
# A list in the format of corpora/<corpus>/consistency-lemmas.txt.
sat

vacuous  # refutable
vampire_silent
absent
EOF
cp "$old_list" "$tmp/old-list.orig"

curate() {
  PATH="$stub_path" bash "$curate" "$@" > "$tmp/curate.log" 2>&1 ||
    fail "curate-consistency-lemmas.sh $* failed:"$'\n'"$(cat "$tmp/curate.log")"
}

expect_file() {
  local file="$1" expected="$2"
  [ "$(cat "$file")" = "$expected" ] ||
    fail "$(basename "$file") differs from the expected contents:"$'\n'"$(diff <(echo "$expected") "$file")"
}

expect_error() {
  local message="$1"
  shift
  if PATH="$stub_path" bash "$curate" "$@" > "$tmp/curate.log" 2>&1; then
    fail "curate-consistency-lemmas.sh $* succeeded"
  fi
  grep -Fq -- "$message" "$tmp/curate.log" ||
    fail "curate-consistency-lemmas.sh $* failed without '$message':"$'\n'"$(cat "$tmp/curate.log")"
}

# One row: the lemma, the hash of its rewritten problem and the given columns.
row() {
  local name="$1"
  shift
  local IFS=$'\t'
  echo "$name"$'\t'"$(rewritten_hash "$name")"$'\t'"$*"
}

tab=$'\t'

# Without --against every problem is a candidate.  A prover that prints
# nothing fails its make target, which is a verdict of "none", not an error.
curate "$problems" "$tmp/all" 5
expect_file "$tmp/all" "sat
unlisted"
expect_file "$tmp/all.vacuous" "vacuous"
expect_file "$tmp/all.rows.tsv" "lemma${tab}input_sha256${tab}eprover${tab}vampire${tab}verdict
$(row e_silent none CounterSatisfiable NORESULT)
$(row sat Satisfiable Satisfiable KEEP)
$(row unlisted Satisfiable Satisfiable KEEP)
$(row vacuous ContradictoryAxioms ContradictoryAxioms VACUOUS)
$(row vampire_silent Satisfiable none NORESULT)
$(row vampire_timeout Satisfiable Timeout NORESULT)"
grep -Fqx "noresult: 3" "$tmp/curate.log" || fail "the summary did not count the unanswered lemmas"

# A LIMIT takes the first problems by name.
curate "$problems" "$tmp/limited" 5 2
expect_file "$tmp/limited" "sat"
[ "$(wc -l < "$tmp/limited.rows.tsv")" -eq 3 ] || fail "LIMIT 2 reported other than two rows"

# --keep keeps the rewritten problems and the outputs the rows were read
# from, in the layout of eval/atp/Makefile.  It refuses a directory that
# exists already, which it leaves as it is, and one whose parent does not
# exist, before any prover runs or anything is written.
curate --keep "$tmp/kept" --refuters cvc4 "$problems" "$tmp/kept-run" 5
[ "$(sha256sum < "$tmp/kept/i/f/vacuous.p" | awk '{ print $1 }')" = "$(rewritten_hash vacuous)" ] ||
  fail "--keep did not keep the rewritten problem of a row"
candidates=$(cd "$problems" && ls)
for prover in eprover vampire cvc4; do
  [ "$(cd "$tmp/kept/o/$prover" && ls)" = "$candidates" ] ||
    fail "--keep did not keep an output of $prover for every candidate"
done
grep -Fqx "% SZS status ContradictoryAxioms" "$tmp/kept/o/eprover/vacuous.p" ||
  fail "--keep did not keep the output E prover's verdict was read from"
grep -Fqx "fof(a, hypothesis, p)." "$tmp/kept/eprover/i/f/vacuous.p" ||
  fail "--keep did not keep the problem E prover was given"
grep -Fqx "fof(a, axiom, p)." "$tmp/kept/i/f/vacuous.p" ||
  fail "--keep kept a rewritten problem whose axioms are not axioms"
grep -Fqx "unknown" "$tmp/kept/o/cvc4/vacuous.p" ||
  fail "--keep did not keep the output of a refuter"
keep_error="Cannot create the directory given to --keep, which must not exist yet and whose parent must"
rm -f "$prover_calls"
expect_error "$keep_error: $tmp/kept" --keep "$tmp/kept" "$problems" "$tmp/bad" 5
[ -f "$tmp/kept/i/f/vacuous.p" ] || fail "a refused --keep directory that existed was changed"
expect_error "$keep_error: $tmp/none/kept" --keep "$tmp/none/kept" "$problems" "$tmp/bad" 5
if [ -e "$tmp/bad" ] || [ -e "$tmp/none" ]; then
  fail "a refused --keep directory let the script write something"
fi
[ ! -e "$prover_calls" ] || fail "a refused --keep directory let a prover run"

# --against reports exactly the listed lemmas, the absent one as MISSING, and
# leaves the list alone.  A refuter that does not answer changes nothing.
curate --against "$old_list" --refuters cvc4 "$problems" "$tmp/against" 5
expect_file "$tmp/against" "sat"
expect_file "$tmp/against.vacuous" "vacuous"
expect_file "$tmp/against.rows.tsv" "lemma${tab}input_sha256${tab}eprover${tab}vampire${tab}cvc4${tab}verdict
absent${tab}-${tab}-${tab}-${tab}-${tab}MISSING
$(row sat Satisfiable Satisfiable unknown KEEP)
$(row vacuous ContradictoryAxioms ContradictoryAxioms unknown VACUOUS)
$(row vampire_silent Satisfiable none unknown NORESULT)"
grep -Fqx "missing:  1" "$tmp/curate.log" || fail "the summary did not count the missing lemma"
cmp -s "$old_list" "$tmp/old-list.orig" || fail "--against modified the list"

# A refuter's "unsat" makes even a lemma E prover and Vampire keep VACUOUS,
# while its "sat" does not stand in for Vampire's missing answer.
curate --against "$old_list" --refuters "z3 cvc4" "$problems" "$tmp/refuted" 5
expect_file "$tmp/refuted" ""
expect_file "$tmp/refuted.vacuous" "sat
vacuous"
expect_file "$tmp/refuted.rows.tsv" "lemma${tab}input_sha256${tab}eprover${tab}vampire${tab}z3${tab}cvc4${tab}verdict
absent${tab}-${tab}-${tab}-${tab}-${tab}-${tab}MISSING
$(row sat Satisfiable Satisfiable unsat unknown VACUOUS)
$(row vacuous ContradictoryAxioms ContradictoryAxioms unknown unknown VACUOUS)
$(row vampire_silent Satisfiable none sat unknown NORESULT)"
cmp -s "$old_list" "$tmp/old-list.orig" || fail "--against modified the list"

# A candidate whose conjecture cannot be rewritten is an error in both modes,
# not a MISSING row; a problem that is no candidate is not read.
bad_problems="$tmp/bad-problems"
mkdir -p "$bad_problems"
cp "$problems/sat.p" "$bad_problems/"
printf 'fof(a, axiom, p).\n' > "$bad_problems/none.p"
printf 'fof(a, axiom, p).\nfof(c, conjecture, q).\nfof(d, conjecture, r).\n' \
  > "$bad_problems/two.p"
expect_error "did not rewrite exactly one conjecture in $bad_problems/none.p: found 0" \
  "$bad_problems" "$tmp/bad" 5
echo two > "$tmp/two.lst"
expect_error "did not rewrite exactly one conjecture in $bad_problems/two.p: found 2" \
  --against "$tmp/two.lst" "$bad_problems" "$tmp/bad" 5
echo sat > "$tmp/sat.lst"
curate --against "$tmp/sat.lst" "$bad_problems" "$tmp/sat-only" 5
expect_file "$tmp/sat-only" "sat"

# A prover target that never ran leaves no output, which is an error rather
# than a lemma without an answer: here the directory of Vampire's outputs
# cannot be created.
real_mkdir=$(command -v mkdir)
cat > "$bin/mkdir" <<EOF
#!/usr/bin/env bash
case "\${*: -1}" in
  o/vampire) echo "mkdir: cannot create directory 'o/vampire': Permission denied" >&2; exit 1 ;;
esac
exec "$real_mkdir" "\$@"
EOF
chmod +x "$bin/mkdir"
expect_error "The vampire target of eval/atp/Makefile left no output for e_silent; make log:" \
  "$problems" "$tmp/bad" 5
grep -Fq "cannot create directory 'o/vampire'" "$tmp/curate.log" ||
  fail "the error did not print the make log:"$'\n'"$(cat "$tmp/curate.log")"
# A run that fails removes the directory given to --keep.
expect_error "The vampire target of eval/atp/Makefile left no output" \
  --keep "$tmp/kept-failed" "$problems" "$tmp/bad" 5
[ ! -e "$tmp/kept-failed" ] || fail "a failed run left the directory given to --keep"
rm "$bin/mkdir"

expect_error "Unknown refuter: spass" --refuters "z3 spass" "$problems" "$tmp/bad"
expect_error "Refusing to overwrite the list given to --against" \
  --against "$old_list" "$problems" "$old_list"
cmp -s "$old_list" "$tmp/old-list.orig" || fail "a refused run modified the list"
expect_error "--against reports every entry" --against "$old_list" "$problems" "$tmp/bad" 5 1
expect_error "Unknown argument: --bogus" --bogus "$problems" "$tmp/bad"
rm "$bin/cvc4"
if PATH=/usr/bin:/bin command -v cvc4 >/dev/null 2>&1; then
  echo "test_curate_consistency_lemmas: cvc4 is installed system-wide; not checking its absence"
else
  expect_error "Refuter cvc4 not found on PATH: cvc4" --refuters cvc4 "$problems" "$tmp/bad"
fi
for output in "$tmp/bad" "$tmp/bad.vacuous" "$tmp/bad.rows.tsv"; do
  [ ! -e "$output" ] || fail "a failed run wrote $output"
done

echo "test_curate_consistency_lemmas: OK"
