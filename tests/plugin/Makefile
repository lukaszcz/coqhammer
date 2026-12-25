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
MEANING_LIB := transl-meaning-lib.sh transl-canon.awk atp-lib.sh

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
	grep -Fq "erasure_blacklist.blkt_id'" erasure_blacklist.p
	! grep -q 'BlktHidden' erasure_blacklist.p

case_prop_transl.vo: case_prop_transl.v
	$(COQC) case_prop_transl.v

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
	if grep -q '^Error: Not found:' extraction_transl.out || ! ./check-extraction-transl.sh "$$tmp"; then \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; \
	fi; \
	dump_extractions=$$(grep -Fc 'Extracting features...' extraction_transl.out || true); \
	if [ "$$dump_extractions" -ne 2 ]; then \
	  echo "Two dumps ran feature extraction $$dump_extractions times (expected once each)"; \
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
	-rm -rf *.vo *.glob *.out .*.aux deep_premise.p erasure_blacklist.p

.PHONY: all test-no-provers test-extraction test-consistency clean
