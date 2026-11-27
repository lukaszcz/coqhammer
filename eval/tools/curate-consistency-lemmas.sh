#!/usr/bin/env bash
# Curate a consistency lemma list from a corpus's generated ATP problems.
#
# The false-conjecture check expects the axioms of a goal to be satisfiable.
# The goal's own hypotheses are among those axioms, so a vacuously true lemma
# is refutable however faithful the translation is.  Rather than guess which
# lemmas those are, replace each conjecture with $false, run the provers, and
# keep only the lemmas that survive.
#
# Curation uses a longer limit than the check it curates for: a lemma whose
# refutation needs more time than the check allows would pass here and fire
# later, so the margin is what makes the resulting list stable.  The default
# CURATE_TIM, 10 s, is five times the 2 s of the consistency check of
# run-confirmation-grid.sh; a caller that checks at 10 s, as the consistency
# runs on the lists of eval/frozen do, passes a larger CURATE_TIM.
#
# Usage: curate-consistency-lemmas.sh [--against OLDLIST] [--refuters "z3 cvc4"]
#                                     [--keep DIR]
#                                     PROBLEM_DIR OUT_FILE [CURATE_TIM] [LIMIT]
#
# Every prover runs on the rewritten problems with the command line of
# eval/atp/Makefile, at CURATE_TIM seconds (10 by default), E prover on them
# in the form of consistency_problems_for_prover in grid-checkpoint-lib.sh,
# in which it searches the whole axiom set.  A lemma is
# VACUOUS when any prover refutes its problem (the hit pattern of the
# consistency check), KEEP when E prover and Vampire both report it
# (counter)satisfiable, and NORESULT otherwise.  LIMIT, when positive, takes
# only the first LIMIT problems by name.
#
# --against OLDLIST  takes as candidates exactly the entries of OLDLIST, a
#                    lemma list in the format of consistency-lemmas.txt, and
#                    reports each of them; an entry with no rewritten problem
#                    in PROBLEM_DIR is MISSING.  OLDLIST itself is never
#                    written, and none of the outputs may be it.  Takes no
#                    LIMIT.
# --refuters NAMES   also runs each named prover, z3 or cvc4, but only as a
#                    refuter: its refutation makes a lemma VACUOUS, while its
#                    failure to answer changes nothing, since KEEP rests on E
#                    prover and Vampire alone.
# --keep DIR         also keeps what the rows were read from: the rewritten
#                    problems as DIR/i/f/<lemma>.p, the form E prover is
#                    given as DIR/eprover/i/f/<lemma>.p, and the output of
#                    each prover as DIR/o/<prover>/<lemma>.p, the layout of
#                    eval/atp/Makefile.  DIR must not exist yet; its parent
#                    must.  It is created before any prover runs, and a run
#                    that fails removes it again.
#
# Writes OUT_FILE (the KEEP names), OUT_FILE.vacuous (the VACUOUS names) and
# OUT_FILE.rows.tsv, with a header and one row per candidate: the lemma, the
# sha256 of its rewritten problem, the raw verdict of each prover (its status
# as szs_status in grid-checkpoint-lib.sh reads it, else a bare
# sat/unsat/unknown line, else "none") and KEEP, VACUOUS, NORESULT or MISSING.
# A MISSING row has "-" in the hash and verdict columns.
#
# A candidate whose problem has other than one conjecture to rewrite is an
# error, as is a prover target that left no output; nothing is written then.
set -euo pipefail

usage() {
  sed -n 's/^# \{0,1\}//; 17,19p' "${BASH_SOURCE[0]}"
}

eval_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
# shellcheck source=eval/cli-lib.sh
# shellcheck disable=SC1091
source "$eval_dir/cli-lib.sh"
# shellcheck source=eval/grid-checkpoint-lib.sh
# shellcheck disable=SC1091
source "$eval_dir/grid-checkpoint-lib.sh"

against=
keep_dir=
requested_refuters=()
positional=()
while [ "$#" -gt 0 ]; do
  case "$1" in
    --against) need_value "$@"; against="$2"; shift 2 ;;
    --refuters) need_value "$@"; read -ra requested_refuters <<< "$2"; shift 2 ;;
    --keep) need_value "$@"; keep_dir="$2"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    --) shift; positional+=("$@"); break ;;
    -*) echo "Unknown argument: $1" >&2; usage >&2; exit 2 ;;
    *) positional+=("$1"); shift ;;
  esac
done
if [ "${#positional[@]}" -lt 2 ] || [ "${#positional[@]}" -gt 4 ]; then
  usage >&2
  exit 2
fi
problem_dir=${positional[0]}
out_file=${positional[1]}
curate_tim=${positional[2]:-10}
limit=${positional[3]:-0}

if [[ ! "$curate_tim" =~ ^[1-9][0-9]*$ ]]; then
  echo "CURATE_TIM must be a positive integer: $curate_tim" >&2
  exit 2
fi
if [[ ! "$limit" =~ ^[0-9]+$ ]]; then
  echo "LIMIT must be a non-negative integer: $limit" >&2
  exit 2
fi
if [ ! -d "$problem_dir" ]; then
  echo "Problem directory not found: $problem_dir" >&2
  exit 2
fi
if [ -n "$against" ]; then
  if [ ! -f "$against" ]; then
    echo "Lemma list not found: $against" >&2
    exit 2
  fi
  if [ "$limit" -gt 0 ]; then
    echo "--against reports every entry of $against, so it takes no LIMIT" >&2
    exit 2
  fi
  for output in "$out_file" "$out_file.vacuous" "$out_file.rows.tsv"; do
    if [ "$output" -ef "$against" ]; then
      echo "Refusing to overwrite the list given to --against: $output" >&2
      exit 2
    fi
  done
fi

require_cmd() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "${2:-Required command} not found on PATH: $1" >&2
    exit 2
  fi
}

# The provers by their target names in eval/atp/Makefile; E prover and Vampire
# come first, since KEEP reads their verdicts.
provers=(eprover vampire)
require_cmd eprover
require_cmd vampire
require_cmd htimeout
for refuter in "${requested_refuters[@]}"; do
  case "$refuter" in
    z3) require_cmd z3_tptp "Refuter z3" ;;
    cvc4) require_cmd cvc4 "Refuter cvc4" ;;
    *) echo "Unknown refuter: $refuter (expected z3 or cvc4)" >&2; exit 2 ;;
  esac
  array_contains "$refuter" "${provers[@]}" || provers+=("$refuter")
done

# DIR is created before any work, so that a DIR that cannot be created stops
# the run before a prover runs, and removed again by a run that fails.
work=
keep_made=false
cleanup() {
  local status=$?
  if [ -n "$work" ]; then
    rm -rf "$work"
  fi
  if [ "$status" -ne 0 ] && [ "$keep_made" = true ]; then
    rm -rf "$keep_dir"
  fi
}
trap cleanup EXIT
if [ -n "$keep_dir" ]; then
  if ! mkdir -- "$keep_dir"; then
    echo "Cannot create the directory given to --keep, which must not exist yet and whose parent must: $keep_dir" >&2
    exit 2
  fi
  keep_made=true
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/curate-lemmas.XXXXXX")
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

# Rewrite the candidates' problems into i/f, where eval/atp/Makefile reads
# them, and list every candidate by name, those without a problem included.
mkdir -p "$work/i/f"
python3 - "$problem_dir" "$work/i/f" "$limit" "$against" > "$work/candidates.txt" <<'PY'
import pathlib, re, sys
src = pathlib.Path(sys.argv[1]); dst = pathlib.Path(sys.argv[2])
limit = int(sys.argv[3]); against = sys.argv[4]
problems = {path.stem: path for path in src.glob('*.p')}
if against:
    entries = (line.split('#', 1)[0].strip()
               for line in pathlib.Path(against).read_text().splitlines())
    names = sorted({entry for entry in entries if entry})
else:
    names = sorted(problems)
    if limit > 0:
        names = names[:limit]
for name in names:
    if name in problems:
        path = problems[name]
        text, n = re.subn(r"fof\(([^,]+),\s*conjecture,\s*.*?\)\.\s*$",
                          r"fof(\1, conjecture, $false).", path.read_text(), flags=re.M)
        if n != 1:
            raise SystemExit(f"did not rewrite exactly one conjecture in {path}: found {n}")
        (dst / f"{name}.p").write_text(text)
    print(name)
PY

jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
# make fails a target whose prover printed nothing the Makefile's filter keeps,
# or was killed by the htimeout backstop; its output is then empty, a verdict
# of "none".  A target that left no output at all never ran its prover.  E
# prover runs in a tree of its own, on its form of the problems, and its
# outputs join those of the other provers.
mkdir -p "$work/eprover" "$work/o"
cp -R "$work/i" "$work/eprover/"
consistency_problems_for_prover eprover "$work/eprover/i/f"
make -C "$work/eprover" -f "$eval_dir/atp/Makefile" -k -j "$jobs" TIM="$curate_tim" \
  eprover > "$work/make.log" 2>&1 || true
if [ -d "$work/eprover/o/eprover" ]; then
  mv "$work/eprover/o/eprover" "$work/o/"
fi
make -C "$work" -f "$eval_dir/atp/Makefile" -k -j "$jobs" TIM="$curate_tim" \
  "${provers[@]:1}" >> "$work/make.log" 2>&1 || true
while IFS= read -r name; do
  [ -f "$work/i/f/$name.p" ] || continue
  for prover in "${provers[@]}"; do
    if [ ! -f "$work/o/$prover/$name.p" ]; then
      echo "The $prover target of eval/atp/Makefile left no output for $name; make log:" >&2
      cat "$work/make.log" >&2
      exit 1
    fi
  done
done < "$work/candidates.txt"

raw_verdict() {
  local output="$1" line
  szs_status "$output" && return 0
  if line=$(grep -Ex -m 1 'sat|unsat|unknown' "$output" 2>/dev/null); then
    printf '%s\n' "$line"
  else
    echo none
  fi
}

{
  printf 'lemma\tinput_sha256'
  printf '\t%s' "${provers[@]}"
  printf '\tverdict\n'
  while IFS= read -r name; do
    problem="$work/i/f/$name.p"
    printf '%s' "$name"
    if [ ! -f "$problem" ]; then
      printf '\t-'
      printf '\t-%.0s' "${provers[@]}"
      printf '\tMISSING\n'
      continue
    fi
    printf '\t%s' "$(hash_file "$problem")"
    refuted=false
    verdicts=()
    for prover in "${provers[@]}"; do
      output="$work/o/$prover/$name.p"
      verdicts+=("$(raw_verdict "$output")")
      if grep -Eq "$CONSISTENCY_HIT_RE" "$output" 2>/dev/null; then
        refuted=true
      fi
    done
    printf '\t%s' "${verdicts[@]}"
    # KEEP requires a conclusive satisfiability verdict from both E prover and
    # Vampire: timeouts and other inconclusive statuses (ResourceOut, GaveUp,
    # ...) must not let a possibly-vacuous lemma slip into the consistency
    # list.  The check runs both, so one of them refuting is enough to fail a
    # real run.
    if [ "$refuted" = true ]; then
      printf '\tVACUOUS\n'
    elif [[ "${verdicts[0]}" =~ ^(Counter)?Satisfiable$ ]] &&
        [[ "${verdicts[1]}" =~ ^(Counter)?Satisfiable$ ]]; then
      printf '\tKEEP\n'
    else
      printf '\tNORESULT\n'
    fi
  done < "$work/candidates.txt"
} > "$work/rows.tsv"

names_with_verdict() {
  awk -F '\t' -v verdict="$1" 'NR > 1 && $NF == verdict { print $1 }' "$work/rows.tsv" | LC_ALL=C sort
}

echo "kept:     $(names_with_verdict KEEP | wc -l)"
echo "vacuous:  $(names_with_verdict VACUOUS | wc -l)"
echo "noresult: $(names_with_verdict NORESULT | wc -l)"
if [ -n "$against" ]; then
  echo "missing:  $(names_with_verdict MISSING | wc -l)"
fi

if [ -n "$keep_dir" ]; then
  cp -R "$work/i" "$work/o" "$keep_dir/"
  mkdir "$keep_dir/eprover"
  cp -R "$work/eprover/i" "$keep_dir/eprover/"
fi
names_with_verdict KEEP > "$out_file"
names_with_verdict VACUOUS > "$out_file.vacuous"
cp "$work/rows.tsv" "$out_file.rows.tsv"
echo "wrote $out_file, $out_file.vacuous and $out_file.rows.tsv"
if [ -n "$keep_dir" ]; then
  echo "kept the rewritten problems and the prover outputs in $keep_dir"
fi
