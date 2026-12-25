COQC ?= rocq c

EXTRACTION_VOS := extraction_matches.vo extraction_deptypes.vo extraction_indexed.vo case_prop_transl.vo extraction_transl.vo

# The tests that need no ATP and start none, which just check and CI run.
# FAKE_VOS run hammer with fake provers in place of the real ones and
# hook_modes.vo the evaluation hook on stored prover outputs.
# premise_isolation.vo needs no prover either, but its goal is an
# Equations-generated function, and coq-equations is not a test dependency of
# coq-hammer; like extraction_deptypes.vo it is therefore reached only through
# tests and tests-plugin.
# Everything else either sets SAutoLimit to 0, which disables that phase and
# hands the goal to the ATPs, or requires a file that does.  prover_selection.vo
# also passes without an ATP, but only vacuously: it checks that `hammer` fails
# when every prover is disabled, which is equally true when no prover exists, so
# running it here would not test detection.
FAKE_VOS := fake_provers.vo fake_cvc5.vo fake_retries.vo

NO_PROVER_VOS := transl.vo erasure_blacklist.vo interrupt.vo deep_premise.vo plugin_test.vo spec_defs.vo $(FAKE_VOS) hook_modes.vo

PLUGIN_VOS := $(NO_PROVER_VOS) lemma_choice.vo basic.vo bugs.vo def_premises.vo prover_selection.vo eprover_status.vo cvc5.vo hashing.vo arith.vo zarith.vo lists.vo misc.vo premise_isolation.vo $(EXTRACTION_VOS)

# The helpers of the translation checks; see transl-meaning-lib.sh.
MEANING_LIB := transl-assert-lib.sh transl-meaning-lib.sh transl-canon.awk atp-lib.sh

all: $(PLUGIN_VOS)
	COQC="$(COQC)" ./check-consistency.sh

test-no-provers: $(NO_PROVER_VOS)

test-extraction: $(EXTRACTION_VOS) spec_defs.vo
	COQC="$(COQC)" ./check-consistency.sh

test-consistency: extraction_deptypes.vo spec_defs.vo
	COQC="$(COQC)" ./check-consistency.sh

transl.vo: transl.v
	$(COQC) transl.v > transl.out 2>&1
	@if grep -q 'Init\.Logic\.' transl.out; then \
	  echo "Translation sanity check FAILED: logical constants not translated to FOL:"; \
	  cat transl.out; rm -f transl.vo transl.out; exit 1; \
	fi
	@rm -f transl.out

plugin_test.vo: plugin_test.v
	$(COQC) plugin_test.v

lemma_choice.vo: lemma_choice.v
	$(COQC) lemma_choice.v

basic.vo: basic.v
	$(COQC) basic.v

bugs.vo: bugs.v
	$(COQC) bugs.v

def_premises.vo: def_premises.v
	@set -e; \
	$(COQC) def_premises.v > def_premises.out 2>&1 || { \
	  cat def_premises.out; rm -f def_premises.vo def_premises.out; exit 1; \
	}; \
	premises=$$(grep -Fxc 'Current value of Hammer DefinitionPremises is 32' def_premises.out || true); \
	features=$$(grep -Fxc 'Current value of Hammer DefinitionFeatures is 16' def_premises.out || true); \
	if [ "$$premises" -ne 2 ] || [ "$$features" -ne 2 ]; then \
	  echo "definition option default/reset check FAILED"; cat def_premises.out; \
	  rm -f def_premises.vo def_premises.out; exit 1; \
	fi; \
	rm -f def_premises.out

prover_selection.vo: prover_selection.v
	$(COQC) prover_selection.v

eprover_status.vo: eprover_status.v
	$(COQC) eprover_status.v

cvc5.vo: cvc5.v
	$(COQC) cvc5.v

hashing.vo: hashing.v
	$(COQC) hashing.v

arith.vo: arith.v
	$(COQC) arith.v

zarith.vo: zarith.v
	$(COQC) zarith.v

lists.vo: lists.v
	$(COQC) lists.v

misc.vo: misc.v
	$(COQC) misc.v

extraction_matches.vo: extraction_matches.v
	$(COQC) extraction_matches.v

extraction_deptypes.vo: extraction_deptypes.v
	$(COQC) extraction_deptypes.v

extraction_indexed.vo: extraction_indexed.v extraction_deptypes.vo
	$(COQC) extraction_indexed.v

erasure_blacklist.vo: erasure_blacklist.v
	$(COQC) erasure_blacklist.v

case_prop_transl.vo: case_prop_transl.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) case_prop_transl.v > case_prop_transl.out 2>&1 || { \
	  cat case_prop_transl.out; rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.case_prop[$$]lower:' case_prop_transl.out || { \
	  echo "proposition-valued case lower-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.case_prop[$$]upper:' case_prop_transl.out || { \
	  echo "proposition-valued case upper-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.compound_case_prop[$$]link:' case_prop_transl.out || { \
	  echo "compound proposition case link check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_case_Corelib\.Init\.Datatypes\.nat[$$][0-9]+[$$]lower:.*[$$]HasType.*Corelib\.Init\.Datatypes\.nat' case_prop_transl.out || { \
	  echo "compound proposition case typed auxiliary check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.false_case_prop[$$]lower:.*[$$]False' case_prop_transl.out || { \
	  echo "empty proposition case inhabitation-guard check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.false_case_prop[$$]upper:.*[$$]False' case_prop_transl.out || { \
	  echo "empty proposition case upper-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.eq_case_prop[$$]lower:' case_prop_transl.out || { \
	  echo "indexed proposition case lower-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.eq_case_prop[$$]upper:' case_prop_transl.out || { \
	  echo "indexed proposition case upper-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	if grep -Eq '^\$$_def_case_prop_transl\.eq_case_prop[$$](lower|upper):.*3_e' case_prop_transl.out; then \
	  echo "indexed proposition case leaked its erased proof variable"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; \
	fi; \
	two_false_line=$$(grep -E '^\$$_def_case_prop_transl\.two_false_case_props:' case_prop_transl.out || true); \
	false_case_occurrences=$$(printf '%s\n' "$$two_false_line" | \
	  grep -Eo '\$$_case_Corelib\.Init\.Logic\.False[$$][0-9]+' | wc -l); \
	false_case_symbols=$$(printf '%s\n' "$$two_false_line" | \
	  grep -Eo '\$$_case_Corelib\.Init\.Logic\.False[$$][0-9]+' | sort -u | wc -l); \
	if [ "$$false_case_occurrences" -ne 2 ] || [ "$$false_case_symbols" -ne 2 ]; then \
	  echo "distinct proof-dependent case occurrence identity check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; \
	fi; \
	grep -Eq '^\$$_def_case_prop_transl\.sumbool_case_prop[$$]lower:' case_prop_transl.out || { \
	  echo "proof-payload proposition case lower-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.sumbool_case_prop[$$]upper:' case_prop_transl.out || { \
	  echo "proof-payload proposition case upper-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.vec_case_prop[$$]lower:.*1_n = Corelib\.Init\.Datatypes\.O.*1_n = \(Corelib\.Init\.Datatypes\.S @' case_prop_transl.out || { \
	  echo "general indexed proposition case lower-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.vec_case_prop[$$]upper:.*1_n = Corelib\.Init\.Datatypes\.O.*1_n = \(Corelib\.Init\.Datatypes\.S @' case_prop_transl.out || { \
	  echo "general indexed proposition case upper-bound check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.compound_eq_case_prop[$$]link:' case_prop_transl.out || { \
	  echo "compound indexed proof case link check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.nested_eq_case_prop[$$]link:' case_prop_transl.out || { \
	  echo "nested compound proof case link check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Eq '^\$$_def_case_prop_transl\.compound_false_case_prop[$$]link:' case_prop_transl.out || { \
	  echo "compound erased-proof case link check FAILED"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	if grep -Eq '^\$$_def_case_prop_transl\.compound_false_case_prop[$$]link:.*\(\$$_case_Corelib\.Init\.Logic\.False[$$][0-9]+ @' case_prop_transl.out; then \
	  echo "compound erased-proof case retained an application argument"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; \
	fi; \
	if grep -Eq '\$$_generic_case_' case_prop_transl.out; then \
	  echo "proposition-valued case emitted a generic fallback"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; \
	fi; \
	if grep -Eq 'Corelib\.Init\.Logic\.(and|or|not|iff|eq|ex|all)([[:space:]]|\))' case_prop_transl.out; then \
	  echo "proposition-valued case leaked raw logical parameters"; cat case_prop_transl.out; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; \
	fi; \
	grep -Fq "'\$$_inversion_case_prop_transl.delivery_box'" "$$tmp/case-structural-delivery.p" || { \
	  echo "case structural inversion delivery check FAILED"; cat "$$tmp/case-structural-delivery.p"; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_inj_case_prop_transl.delivery_left'" "$$tmp/case-structural-delivery.p" || { \
	  echo "case structural injectivity delivery check FAILED"; cat "$$tmp/case-structural-delivery.p"; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_discrim_case_prop_transl.delivery_left\$$case_prop_transl.delivery_right'" "$$tmp/case-structural-delivery.p" || { \
	  echo "case structural discrimination delivery check FAILED"; cat "$$tmp/case-structural-delivery.p"; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_inversion_case_prop_transl.delivery_box'" "$$tmp/case-structural-cache-hit.p" || { \
	  echo "cached case structural dependency replay check FAILED"; cat "$$tmp/case-structural-cache-hit.p"; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_discrim_case_prop_transl.delivery_left\$$case_prop_transl.delivery_right'" "$$tmp/case-structural-cache-hit.p" || { \
	  echo "cross-owner cached case structural discrimination replay check FAILED"; cat "$$tmp/case-structural-cache-hit.p"; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	warm_case=$$(grep -E '^\$$_def_case_prop_transl\.delivery_cache_warm:' case_prop_transl.out | \
	  grep -Eo '\$$_case_case_prop_transl\.delivery_box[$$][0-9]+' | head -n 1); \
	hit_cases=$$(grep -E '^\$$_def_case_prop_transl\.delivery_cache_hit:' case_prop_transl.out | \
	  grep -Eo '\$$_case_case_prop_transl\.delivery_box[$$][0-9]+' || true); \
	[ -n "$$warm_case" ] && \
	[ $$(printf '%s\n' "$$hit_cases" | grep -c .) -eq 2 ] && \
	[ $$(printf '%s\n' "$$hit_cases" | sort -u | grep -c .) -eq 1 ] && \
	[ "$$(printf '%s\n' "$$hit_cases" | head -n 1)" = "$$warm_case" ] || { \
	  echo "cross-owner case cache hit was not exercised"; \
	  grep -E '^\$$_def_case_prop_transl\.delivery_cache_(warm|hit):' case_prop_transl.out || true; \
	  rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_inversion_case_prop_transl.prop_case_box'" "$$tmp/prop-case-structural.p" || { \
	  echo "proposition-valued case structural inversion delivery check FAILED"; \
	  cat "$$tmp/prop-case-structural.p"; rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	grep -Fq "'\$$_discrim_case_prop_transl.prop_case_left\$$case_prop_transl.prop_case_right'" "$$tmp/prop-case-structural.p" || { \
	  echo "proposition-valued case structural discrimination delivery check FAILED"; \
	  cat "$$tmp/prop-case-structural.p"; rm -f case_prop_transl.vo case_prop_transl.out; exit 1; }; \
	rm -f case_prop_transl.out

premise_isolation.vo: premise_isolation.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" timeout 180 $(COQC) premise_isolation.v > premise_isolation.out 2>&1 || { \
	  echo "premise_isolation.v failed or timed out"; cat premise_isolation.out; \
	  rm -f premise_isolation.vo premise_isolation.out; exit 1; }; \
	cmp "$$tmp/premise_seq128.p" "$$tmp/premise_fresh128.p" || { \
	  echo "sequential and fresh bounded 128-premise POPLMark problems differ"; \
	  rm -f premise_isolation.vo premise_isolation.out; exit 1; }; \
	n32=$$(grep -c '^fof(' "$$tmp/premise_seq32.p"); \
	n64=$$(grep -c '^fof(' "$$tmp/premise_seq64.p"); \
	n128=$$(grep -c '^fof(' "$$tmp/premise_seq128.p"); \
	[ "$$n32" -lt "$$n64" ] && [ "$$n64" -lt "$$n128" ] || { \
	  echo "bounded POPLMark premise growth did not preserve increasing translated content: $$n32, $$n64, $$n128"; \
	  rm -f premise_isolation.vo premise_isolation.out; exit 1; }; \
	rm -f premise_isolation.out

extraction_transl.vo: extraction_transl.v extraction_matches.vo extraction_deptypes.vo extraction_indexed.vo check-extraction-transl.sh $(MEANING_LIB)
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) extraction_transl.v > extraction_transl.out 2>&1 || { \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; }; \
	if ! ./check-extraction-transl.sh extraction_transl.out "$$tmp"; then \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; \
	fi; \
	dump_extractions=$$(grep -Fc 'Extracting features...' extraction_transl.out || true); \
	if [ "$$dump_extractions" -ne 1 ]; then \
	  echo "Hammer_dump ran feature extraction $$dump_extractions times (expected once)"; \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; \
	fi; \
	if ! grep -Eq '^fof\(.*conjecture' "$$tmp/hammer_dump_smoke.p"; then \
	  echo "Hammer_dump smoke check FAILED"; cat "$$tmp/hammer_dump_smoke.p" 2>/dev/null || true; \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; \
	fi; \
	rm -f extraction_transl.out

spec_defs.vo: spec_defs.v
	$(COQC) spec_defs.v

fake_setup.vo: fake_setup.v spec_defs.vo
	$(COQC) fake_setup.v

$(FAKE_VOS): %.vo: %.v fake_setup.vo run-fake-provers.sh fake-prover $(wildcard cores/*.out)
	COQC="$(COQC)" ./run-fake-provers.sh $* || { rm -f $@; exit 1; }

hook_modes.vo: hook_modes.v spec_defs.vo run-hook-modes.sh $(wildcard cores/*.out)
	COQC="$(COQC)" ./run-hook-modes.sh || { rm -f hook_modes.vo; exit 1; }

interrupt.vo: interrupt.v
	htimeout 40 sh -c 'out=$$($(COQC) interrupt.v 2>&1 9>&1) || { echo "$$out"; exit 1; }'

deep_lib.vo: deep_lib.v
	$(COQC) deep_lib.v

deep_premise.vo: deep_premise.v deep_lib.vo
	OCAMLRUNPARAM=l=64k $(COQC) deep_premise.v
	grep -Fq "fof('deep_lib.small', axiom" deep_premise.p
	grep -Eq '^fof\(.*conjecture' deep_premise.p

clean:
	-rm -rf *.vo *.glob *.out .*.aux deep_premise.p

.PHONY: all test-no-provers test-extraction test-consistency clean
