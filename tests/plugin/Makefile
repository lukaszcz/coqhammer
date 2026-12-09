COQC ?= rocq c

EXTRACTION_VOS := extraction_matches.vo extraction_deptypes.vo extraction_indexed.vo singleton_premises.vo case_prop_transl.vo extraction_transl.vo erasure_blacklist.vo spec_reconstr.vo guard_omission_transl.vo prop_param_transl.vo membership_bridge_transl.vo applied_typing_transl.vo switches_off_transl.vo omission_limit_poly.vo index_terms_atp.vo guard_clause_factor.vo local_facts_clauses.vo rule_invariance.vo
PLUGIN_VOS := transl.vo plugin_test.vo lemma_choice.vo basic.vo bugs.vo def_premises.vo prover_selection.vo eprover_status.vo hashing.vo arith.vo zarith.vo lists.vo misc.vo arrow_transl.vo type_sharing_transl.vo membership_transl.vo link_erasure_transl.vo defterm_transl.vo lambda_reuse_transl.vo premise_isolation.vo spec_defs.vo chain_defs.vo spec_replay.vo spec_minimize.vo provenance.vo fake_provers.vo hook_modes.vo omission_limit_ext.vo applied_typing_canaries.vo mutual_fixpoints_transl.vo index_terms_transl.vo guard_expansion_bounds.vo spec_template.vo spec_cover.vo pattern_rules_pred.vo pattern_rules_data.vo local_facts.vo inverse_shapes_transl.vo $(EXTRACTION_VOS)

# The tests that pass with no ATP installed, so that CI can run them without
# depending on an external prover.  plugin_test.vo and transl.vo do prove goals,
# but only trivial ones the sauto pretactic phase closes before any ATP is
# consulted; erasure_blacklist.vo, arrow_transl.vo, type_sharing_transl.vo,
# membership_transl.vo, link_erasure_transl.vo, defterm_transl.vo,
# singleton_premises.vo, guard_omission_transl.vo, prop_param_transl.vo,
# membership_bridge_transl.vo, applied_typing_transl.vo,
# switches_off_transl.vo, mutual_fixpoints_transl.vo, index_terms_transl.vo,
# guard_expansion_bounds.vo and inverse_shapes_transl.vo assert on the axioms
# the translation emits and prove nothing -- arrow_transl.vo,
# type_sharing_transl.vo, lambda_reuse_transl.vo,
# guard_omission_transl.vo, prop_param_transl.vo, membership_bridge_transl.vo and
# applied_typing_transl.vo also dump problems for aborted goals,
# mutual_fixpoints_transl.vo dumps the closures of declarations and writes
# minimized problems of a fixed core with hammer_replay_min, the rest only
# translate declarations.
# spec_replay.vo reconstructs goals from fixed ATP outputs in cores/ with
# hammer_replay, which runs no prover; spec_minimize.vo writes the minimized
# problems of such outputs with hammer_replay_min, which runs none either;
# provenance.vo dumps two problems and checks their provenance sidecars;
# spec_template.vo prints the templates of inverses and translates
# declarations; spec_cover.vo prints the covers of families and dumps a
# problem; pattern_rules_pred.vo and pattern_rules_data.vo translate
# families with the rules at their patterns, print covers and dump
# problems; local_facts.vo dumps the problems of goals with the local facts
# of their hypotheses; spec_defs.vo and chain_defs.vo only declare.
# fake_provers.vo runs hammer live, but with the fakes of fakebin/ in place
# of the provers, serving fixed outputs from cores/.
# hook_modes.vo runs the evaluation hook, whose reconstruction mode replays
# fixed outputs from cores/.  omission_limit_ext.vo and
# applied_typing_canaries.vo make the assertions of check-omission-limits.sh
# and check-consistency.sh on the text of the problems that dump with no
# prover, and run none; those checkers make them again with the rest of their
# assertions in test-extraction.
# rule_invariance.vo dumps problems and runs no prover to make them, but its
# checker compares them with canon-rules.py, which needs Python, and has E's
# clausifier read each; it is reached through test-extraction and
# tests-plugin.
# premise_isolation.vo dumps problems too and needs no prover either, but its
# goal is an Equations-generated function, and coq-equations is not a test
# dependency of coq-hammer; like extraction_deptypes.vo it is therefore reached
# only through tests and tests-plugin.
# Everything else either sets SAutoLimit to 0, which disables that phase and
# hands the goal to the ATPs, or requires a file that does.  prover_selection.vo
# also passes without an ATP, but only vacuously: it checks that `hammer` fails
# when every prover is disabled, which is equally true when no prover exists, so
# running it here would not test detection.
NO_PROVER_VOS := plugin_test.vo transl.vo erasure_blacklist.vo arrow_transl.vo type_sharing_transl.vo membership_transl.vo link_erasure_transl.vo defterm_transl.vo lambda_reuse_transl.vo singleton_premises.vo spec_defs.vo chain_defs.vo spec_replay.vo spec_minimize.vo provenance.vo fake_provers.vo hook_modes.vo guard_omission_transl.vo prop_param_transl.vo membership_bridge_transl.vo applied_typing_transl.vo switches_off_transl.vo omission_limit_ext.vo applied_typing_canaries.vo mutual_fixpoints_transl.vo index_terms_transl.vo guard_expansion_bounds.vo spec_template.vo spec_cover.vo pattern_rules_pred.vo pattern_rules_data.vo local_facts.vo inverse_shapes_transl.vo

all: $(PLUGIN_VOS)
	COQC="$(COQC)" ./check-consistency.sh

test-no-provers: $(NO_PROVER_VOS)

test-extraction: $(EXTRACTION_VOS)
	COQC="$(COQC)" ./check-consistency.sh

test-consistency: extraction_deptypes.vo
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

singleton_premises.vo: singleton_premises.v check-singleton-premises.sh transl-assert-lib.sh
	@set -e; \
	$(COQC) singleton_premises.v > singleton_premises.out 2>&1 || { \
	  cat singleton_premises.out; rm -f singleton_premises.vo singleton_premises.out; exit 1; \
	}; \
	if ! ./check-singleton-premises.sh singleton_premises.out; then \
	  cat singleton_premises.out; rm -f singleton_premises.vo singleton_premises.out; exit 1; \
	fi; \
	rm -f singleton_premises.out

erasure_blacklist.vo: erasure_blacklist.v check-erasure-blacklist.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) erasure_blacklist.v > erasure_blacklist.out 2>&1 && \
	bash ./check-erasure-blacklist.sh erasure_blacklist.out "$$tmp/constructor-codes.p" || { \
	  cat erasure_blacklist.out; rm -f erasure_blacklist.vo erasure_blacklist.out; exit 1; }; \
	rm -f erasure_blacklist.out

guard_omission_transl.vo: guard_omission_transl.v check-guard-omission-transl.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) guard_omission_transl.v > guard_omission_transl.out 2>&1 && \
	bash ./check-guard-omission-transl.sh guard_omission_transl.out "$$tmp" || { \
	  cat guard_omission_transl.out; rm -f guard_omission_transl.vo guard_omission_transl.out; exit 1; }; \
	rm -f guard_omission_transl.out

prop_param_transl.vo: prop_param_transl.v check-prop-param-transl.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) prop_param_transl.v > prop_param_transl.out 2>&1 && \
	bash ./check-prop-param-transl.sh "$$tmp" || { \
	  cat prop_param_transl.out; rm -f prop_param_transl.vo prop_param_transl.out; exit 1; }; \
	rm -f prop_param_transl.out

membership_bridge_transl.vo: membership_bridge_transl.v check-membership-bridge-transl.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) membership_bridge_transl.v > membership_bridge_transl.out 2>&1 && \
	bash ./check-membership-bridge-transl.sh membership_bridge_transl.out "$$tmp" || { \
	  cat membership_bridge_transl.out; rm -f membership_bridge_transl.vo membership_bridge_transl.out; exit 1; }; \
	rm -f membership_bridge_transl.out

applied_typing_transl.vo: applied_typing_transl.v check-applied-typing-transl.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) applied_typing_transl.v > applied_typing_transl.out 2>&1 && \
	bash ./check-applied-typing-transl.sh applied_typing_transl.out "$$tmp" || { \
	  cat applied_typing_transl.out; rm -f applied_typing_transl.vo applied_typing_transl.out; exit 1; }; \
	rm -f applied_typing_transl.out

mutual_fixpoints_transl.vo: mutual_fixpoints_transl.v check-mutual-fixpoints-transl.sh transl-assert-lib.sh cores/mutual-odd.out cores/mutual-par.out
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" COQHAMMER_STAGE_R_LOG="$$tmp/decisions.log" \
	  $(COQC) mutual_fixpoints_transl.v > mutual_fixpoints_transl.out 2>&1 && \
	bash ./check-mutual-fixpoints-transl.sh mutual_fixpoints_transl.out "$$tmp" || { \
	  cat mutual_fixpoints_transl.out; rm -f mutual_fixpoints_transl.vo mutual_fixpoints_transl.out; exit 1; }; \
	rm -f mutual_fixpoints_transl.out

index_terms_transl.vo: index_terms_transl.v check-index-terms-transl.sh transl-assert-lib.sh
	@set -e; \
	$(COQC) index_terms_transl.v > index_terms_transl.out 2>&1 && \
	bash ./check-index-terms-transl.sh index_terms_transl.out || { \
	  cat index_terms_transl.out; rm -f index_terms_transl.vo index_terms_transl.out; exit 1; }; \
	rm -f index_terms_transl.out

# Compiled under two stack limits, each with a decision log of its own: the
# expansion of a guard is bounded whatever the stack.  Compiled again with no
# decision log and with one in a directory that does not exist, the standard
# output and error apart: the decision log changes no output.  Each
# compilation runs under a timeout, so that an expansion which does not end
# fails the test.
guard_expansion_bounds.vo: guard_expansion_bounds.v check-guard-expansion-bounds.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	for limit in 16384 32768; do \
	  OCAMLRUNPARAM=l=$$limit COQHAMMER_STAGE_R_LOG="$$tmp/log-$$limit" \
	    timeout 300 $(COQC) guard_expansion_bounds.v > "$$tmp/out-$$limit" 2>&1 || { \
	    echo "guard_expansion_bounds.v failed or timed out under the stack limit $$limit"; \
	    cat "$$tmp/out-$$limit"; rm -f guard_expansion_bounds.vo; exit 1; }; \
	done; \
	for run in unset unwritable; do \
	  if [ "$$run" = unset ]; then log=; else log="$$tmp/missing/log"; fi; \
	  env -u COQHAMMER_STAGE_R_LOG $${log:+COQHAMMER_STAGE_R_LOG="$$log"} \
	    timeout 300 $(COQC) guard_expansion_bounds.v > "$$tmp/out-$$run" 2> "$$tmp/err-$$run" || { \
	    echo "guard_expansion_bounds.v failed or timed out in the run $$run"; \
	    cat "$$tmp/out-$$run" "$$tmp/err-$$run"; rm -f guard_expansion_bounds.vo; exit 1; }; \
	done; \
	bash ./check-guard-expansion-bounds.sh "$$tmp" || { \
	  rm -f guard_expansion_bounds.vo; exit 1; }

switches_off_transl.vo: switches_off_transl.v switches_off_transl.expected check-switches-off-transl.sh transl-assert-lib.sh
	@set -e; \
	$(COQC) switches_off_transl.v > switches_off_transl.out 2>&1 && \
	bash ./check-switches-off-transl.sh switches_off_transl.out || { \
	  cat switches_off_transl.out; rm -f switches_off_transl.vo switches_off_transl.out; exit 1; }; \
	rm -f switches_off_transl.out

# The omission_limit_*.v fixtures are compiled in a temporary directory by
# check-omission-limits.sh, which runs the ATPs on the problems they write
# there.  The target is the object of the last fixture.
omission_limit_poly.vo: omission_limit_ext.v omission_limit_sealed.v omission_limit_sealed_goal.v omission_limit_poly.v check-omission-limits.sh transl-assert-lib.sh atp-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQC="$(COQC)" bash ./check-omission-limits.sh "$$tmp" || { \
	  for log in "$$tmp"/*.log; do echo "== $$log"; cat "$$log"; done; \
	  rm -f omission_limit_poly.vo; exit 1; }; \
	cp "$$tmp/omission_limit_poly.vo" omission_limit_poly.vo

# check-index-terms-atp.sh compiles index_terms_atp.v in a temporary
# directory and runs the ATPs on the problems it dumps there.
index_terms_atp.vo: index_terms_atp.v check-index-terms-atp.sh transl-assert-lib.sh atp-lib.sh cores/index-good.out
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQC="$(COQC)" bash ./check-index-terms-atp.sh "$$tmp" || { \
	  rm -f index_terms_atp.vo; exit 1; }; \
	cp "$$tmp/index_terms_atp.vo" index_terms_atp.vo

# check-guard-clause-factor.sh compiles guard_clause_factor.v in a temporary
# directory, asserts on its output, its decision log and the problems it
# dumps there, compares a part of the output with guard_clause_factor.expected,
# and runs the ATPs on those problems.
guard_clause_factor.vo: guard_clause_factor.v guard_clause_factor.expected check-guard-clause-factor.sh transl-assert-lib.sh atp-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQC="$(COQC)" bash ./check-guard-clause-factor.sh "$$tmp" || { \
	  rm -f guard_clause_factor.vo; exit 1; }; \
	cp "$$tmp/guard_clause_factor.vo" guard_clause_factor.vo

# The same checker in its shapes mode, which runs no prover:
# omission_limit_ext.v alone, whose problems hammer_dump writes, and the
# assertions on their text.
omission_limit_ext.vo: omission_limit_ext.v check-omission-limits.sh transl-assert-lib.sh atp-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQC="$(COQC)" bash ./check-omission-limits.sh "$$tmp" shapes || { \
	  cat "$$tmp/omission_limit_ext.log"; rm -f omission_limit_ext.vo; exit 1; }; \
	cp "$$tmp/omission_limit_ext.vo" omission_limit_ext.vo

# check-consistency.sh compiles the canary sources here and dumps their
# problems to a temporary directory.  In its shapes mode, which runs no
# prover, it compiles the applied typing canaries alone, whose problems
# hammer_dump writes, and makes the assertions on their text.
applied_typing_canaries.vo: applied_typing_canaries.v applied_typing_defs.v check-consistency.sh atp-lib.sh
	COQC="$(COQC)" ./check-consistency.sh shapes || { rm -f applied_typing_canaries.vo; exit 1; }

spec_defs.vo: spec_defs.v
	$(COQC) spec_defs.v

chain_defs.vo: chain_defs.v
	$(COQC) chain_defs.v

inverse_shapes_transl.vo: inverse_shapes_transl.v inverse_shapes_transl.expected check-inverse-shapes-transl.sh transl-assert-lib.sh
	@set -e; \
	$(COQC) inverse_shapes_transl.v > inverse_shapes_transl.out 2>&1 && \
	bash ./check-inverse-shapes-transl.sh inverse_shapes_transl.out || { \
	  cat inverse_shapes_transl.out; rm -f inverse_shapes_transl.vo inverse_shapes_transl.out; exit 1; }; \
	rm -f inverse_shapes_transl.out

spec_template.vo: spec_template.v spec_defs.vo spec_template.expected check-spec-template.sh transl-assert-lib.sh
	@set -e; \
	$(COQC) spec_template.v > spec_template.out 2>&1 && \
	bash ./check-spec-template.sh spec_template.out || { \
	  cat spec_template.out; rm -f spec_template.vo spec_template.out; exit 1; }; \
	rm -f spec_template.out

spec_cover.vo: spec_cover.v spec_defs.vo spec_cover.expected check-spec-cover.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) spec_cover.v > spec_cover.out 2>&1 && \
	bash ./check-spec-cover.sh spec_cover.out "$$tmp" || { \
	  cat spec_cover.out; rm -f spec_cover.vo spec_cover.out; exit 1; }; \
	rm -f spec_cover.out

pattern_rules_pred.vo: pattern_rules_pred.v spec_defs.vo pattern_rules_pred.expected check-pattern-rules-pred.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) pattern_rules_pred.v > pattern_rules_pred.out 2>&1 && \
	bash ./check-pattern-rules-pred.sh pattern_rules_pred.out "$$tmp" || { \
	  cat pattern_rules_pred.out; rm -f pattern_rules_pred.vo pattern_rules_pred.out; exit 1; }; \
	rm -f pattern_rules_pred.out

pattern_rules_data.vo: pattern_rules_data.v spec_defs.vo pattern_rules_data.expected check-pattern-rules-data.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) pattern_rules_data.v > pattern_rules_data.out 2>&1 && \
	bash ./check-pattern-rules-data.sh pattern_rules_data.out "$$tmp" || { \
	  cat pattern_rules_data.out; rm -f pattern_rules_data.vo pattern_rules_data.out; exit 1; }; \
	rm -f pattern_rules_data.out

local_facts.vo: local_facts.v spec_defs.vo chain_defs.vo local_facts.expected check-local-facts.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" COQHAMMER_STAGE_R_LOG="$$tmp/decisions.log" \
	  $(COQC) local_facts.v > local_facts.out 2>&1 && \
	bash ./check-local-facts.sh local_facts.out "$$tmp" "$$tmp/decisions.log" || { \
	  cat local_facts.out; rm -f local_facts.vo local_facts.out; exit 1; }; \
	rm -f local_facts.out

# E's clausifier counts the clauses of the local fact of h : fin (S n) that
# local_facts_clauses.v dumps, and parses the problems of the chains cut
# off there.
local_facts_clauses.vo: local_facts_clauses.v spec_defs.vo chain_defs.vo check-local-facts.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) local_facts_clauses.v > local_facts_clauses.out 2>&1 && \
	bash ./check-local-facts.sh clauses "$$tmp" local_facts_clauses.out || { \
	  cat local_facts_clauses.out; rm -f local_facts_clauses.vo local_facts_clauses.out; exit 1; }; \
	rm -f local_facts_clauses.out

SPEC_CORES := $(wildcard cores/*.out)

# -test-mode makes each Fail print the message the command failed with, which
# the checker asserts.
spec_replay.vo: spec_replay.v spec_defs.vo chain_defs.vo check-spec-replay.sh transl-assert-lib.sh $(SPEC_CORES)
	@set -e; \
	$(COQC) -test-mode spec_replay.v > spec_replay.out 2>&1 && \
	bash ./check-spec-replay.sh spec_replay.out || { \
	  cat spec_replay.out; rm -f spec_replay.vo spec_replay.out; exit 1; }; \
	rm -f spec_replay.out

spec_reconstr.vo: spec_reconstr.v spec_defs.vo chain_defs.vo
	$(COQC) spec_reconstr.v

spec_minimize.vo: spec_minimize.v spec_defs.vo check-spec-minimize.sh transl-assert-lib.sh $(SPEC_CORES)
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) spec_minimize.v > spec_minimize.out 2>&1 && \
	bash ./check-spec-minimize.sh "$$tmp" || { \
	  cat spec_minimize.out; rm -f spec_minimize.vo spec_minimize.out; exit 1; }; \
	rm -f spec_minimize.out

# canon-rules.py reads the Python modules of ../../eval/tools, and is
# checked on problems written by hand before it compares the dumps.
rule_invariance.vo: rule_invariance.v spec_defs.vo chain_defs.vo \
  check-rule-invariance.sh test-canon-rules.sh canon-rules.py \
  transl-assert-lib.sh $(SPEC_CORES) $(wildcard ../../eval/tools/*.py)
	@set -e; \
	bash ./test-canon-rules.sh; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" \
	  $(COQC) rule_invariance.v > rule_invariance.out 2>&1 && \
	bash ./check-rule-invariance.sh rule_invariance.out "$$tmp" || { \
	  cat rule_invariance.out; \
	  rm -f rule_invariance.vo rule_invariance.out; exit 1; }; \
	rm -f rule_invariance.out

provenance.vo: provenance.v check-provenance.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) provenance.v > provenance.out 2>&1 && \
	bash ./check-provenance.sh "$$tmp" || { \
	  cat provenance.out; rm -f provenance.vo provenance.out; exit 1; }; \
	rm -f provenance.out

FAKE_CASES := $(wildcard fake_cases/*.v)

# Each case of fake_cases/ runs in its own rocq process, with the fakes of
# fakebin/ first on PATH; the checker reads what the cases printed and what the
# fakes recorded, all kept in a temporary directory.
fake_provers.vo: fake_provers.v spec_defs.vo $(FAKE_CASES) $(wildcard fakebin/*) run-fake-cases.sh run-cases-lib.sh check-fake-provers.sh transl-assert-lib.sh $(SPEC_CORES)
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	$(COQC) fake_provers.v; \
	PATH="$$PWD/fakebin:$$PATH" COQC="$(COQC)" bash ./run-fake-cases.sh "$$tmp" $(FAKE_CASES) && \
	bash ./check-fake-provers.sh "$$tmp" || { \
	  for out in "$$tmp"/*/out; do echo "== $$out"; cat "$$out"; done; \
	  rm -f fake_provers.vo; exit 1; }

# hook_modes.v is compiled once per configuration of the hook in
# run-hook-modes.sh, each run in a directory of its own in a temporary
# directory, where the hook reads its coqhammer.opt and writes its files;
# check-hook-modes.sh checks the runs.  The target is the object of one run,
# so that the hook never runs here, where it would read and write in this
# directory.
hook_modes.vo: hook_modes.v spec_defs.vo run-hook-modes.sh run-cases-lib.sh check-hook-modes.sh transl-assert-lib.sh $(SPEC_CORES)
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQC="$(COQC)" bash ./run-hook-modes.sh "$$tmp" && \
	bash ./check-hook-modes.sh "$$tmp" || { \
	  for log in "$$tmp"/*/rocq.log; do echo "== $$log"; cat "$$log"; done; \
	  rm -f hook_modes.vo; exit 1; }; \
	cp "$$tmp/check_intros/hook_modes.vo" hook_modes.vo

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

arrow_transl.vo: arrow_transl.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" timeout 600 $(COQC) arrow_transl.v > arrow_transl.out 2>&1 || { \
	  echo "arrow_transl.v failed or timed out; a deep arrow telescope must not"; \
	  echo "translate in time exponential in its depth"; \
	  cat arrow_transl.out; rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	awk '/^arrow_transl: applied typing off$$/ { exit } { print }' arrow_transl.out > "$$tmp/default.out"; \
	awk 'off { print } /^arrow_transl: applied typing off$$/ { off = 1 }' arrow_transl.out > "$$tmp/off.out"; \
	grep -Eq '^\$$_typeof_arrow_transl\.f: \(\(\$$HasType @ arrow_transl\.f\) @ \(\(\$$_arrow @ arrow_transl\.A\) @ arrow_transl\.B\)\)$$' "$$tmp/default.out" || { \
	  echo "instance-position arrow former check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^arrow_transl\.map_len:.*\(\(\$$HasType @ 2_g\) @ \(\(\$$_arrow @ 0_X\) @ 1_Y\)\)' arrow_transl.out || { \
	  echo "quantified premise arrow former check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^\$$_typeof_arrow_transl\.dep: \(\(\$$HasType @ arrow_transl\.dep\) @ \$$_type_[0-9]+\)$$' "$$tmp/default.out" || { \
	  echo "dependent product lifting check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^\$$_typeof_arrow_transl\.propdom: \(\(\$$HasType @ arrow_transl\.propdom\) @ \$$_type_[0-9]+\)$$' "$$tmp/default.out" || { \
	  echo "proposition-domain product lifting check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^\$$_typeof_arrow_transl\.nested: \(\(\$$HasType @ arrow_transl\.nested\) @ \(\(\$$_arrow @ arrow_transl\.A\) @ \(\(\$$_arrow @ arrow_transl\.B\) @ arrow_transl\.A\)\)\)$$' "$$tmp/default.out" || { \
	  echo "nested arrow canonicalization check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^\$$_typeof_arrow_transl\.f\$$applied: !\[(var_0_\$$Anonymous_[0-9]+) : \$$Any\]: \(\(\(=> @ \(\(\$$HasType @ \1\) @ arrow_transl\.A\)\) @ \(\(\$$HasType @ \(arrow_transl\.f @ \1\)\) @ arrow_transl\.B\)\)\)$$' "$$tmp/default.out" || { \
	  echo "applied typing of an arrow check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Fqx '$$_typeof_arrow_transl.propdom$$applied: ((=> @ $$True) @ (($$HasType @ arrow_transl.propdom) @ arrow_transl.A))' "$$tmp/default.out" || { \
	  echo "applied typing of a proposition-domain product check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	for c in dep nested deep; do \
	  grep -Fq "\$$_typeof_arrow_transl.$$c\$$applied: " "$$tmp/default.out" || { \
	    echo "applied typing of $$c check FAILED"; cat arrow_transl.out; \
	    rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	done; \
	grep -Fqx '$$_typeof_arrow_transl.f: (($$HasType @ arrow_transl.f) @ (($$_arrow @ arrow_transl.A) @ arrow_transl.B))' "$$tmp/off.out" && \
	! grep -Fq '$$_typeof_arrow_transl.f$$applied: ' "$$tmp/off.out" || { \
	  echo "typing of an arrow with Hammer AppliedTyping unset check FAILED"; cat arrow_transl.out; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	arrow_axioms=$$(grep -Ec '^\$$_arrow_[0-9]+:' "$$tmp/default.out" || true); \
	if [ "$$arrow_axioms" -lt 1 ]; then \
	  echo "no arrow unfolding axiom was emitted, so the equivalence guard is vacuous"; \
	  cat arrow_transl.out; rm -f arrow_transl.vo arrow_transl.out; exit 1; \
	fi; \
	if grep -E '^\$$_arrow_[0-9]+:' "$$tmp/default.out" | grep -q '<=>'; then \
	  echo "arrow unfolding axiom is an equivalence, which is unsound over empty domains"; \
	  cat arrow_transl.out; rm -f arrow_transl.vo arrow_transl.out; exit 1; \
	fi; \
	grep -Fq "fof('\$$_typeof_h', axiom, c_24__arrow___24t(cX,cY,ch))." "$$tmp/arrow_transl.p" || { \
	  echo "dumped instance-position arrow guard check FAILED"; \
	  grep -F "'\$$_typeof_h'" "$$tmp/arrow_transl.p" || true; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq "^fof\('\\\$$_typeof_h\\\$$applied', axiom, !\[(Vvar__0___24Anonymous__[0-9]+)\]:\(cX___24t\(\1\) => cY___24t\(ch___24a1\(\1\)\)\)\)\.$$" "$$tmp/arrow_transl.p" || { \
	  echo "dumped applied typing of an arrow check FAILED"; \
	  grep -F "'\$$_typeof_h" "$$tmp/arrow_transl.p" || true; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	grep -Eq '^fof\(.[^$$][^,]*, axiom, !\[[^]]*\]:.*c_24__arrow___24t\(V[A-Za-z0-9_]+,V[A-Za-z0-9_]+,V[A-Za-z0-9_]+\)' \
	  "$$tmp/arrow_transl.p" || { \
	  echo "dumped quantified premise arrow guard check FAILED"; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	tdef_arrows=$$(grep -Fc "fof('\$$tdef_\$$_arrow'," "$$tmp/arrow_transl.p" || true); \
	if [ "$$tdef_arrows" -ne 1 ]; then \
	  echo "expected exactly one \$$tdef_\$$_arrow axiom, found $$tdef_arrows"; \
	  grep -F "tdef_\$$_arrow" "$$tmp/arrow_transl.p" || true; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; \
	fi; \
	grep -Fq "fof('\$$tdef_\$$_arrow', axiom, ![V_24X1,V_24X2,V_24Y]:(c_24__arrow___24t(V_24X1,V_24X2,V_24Y) <=> t(V_24Y, c_24__arrow___24a2(V_24X1,V_24X2))))." "$$tmp/arrow_transl.p" || { \
	  echo "arrow former arity check FAILED"; \
	  grep -F "tdef_\$$_arrow" "$$tmp/arrow_transl.p" || true; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; }; \
	dumped_arrow_axioms=$$(grep -Ec '^fof\(.\$$_arrow_[0-9]+.' "$$tmp/arrow_transl.p" || true); \
	if [ "$$dumped_arrow_axioms" -lt 1 ]; then \
	  echo "the dumped problem has no arrow unfolding axiom, so its equivalence guard is vacuous"; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; \
	fi; \
	if grep -E '^fof\(.\$$_arrow_[0-9]+.' "$$tmp/arrow_transl.p" | grep -q '<=>'; then \
	  echo "dumped arrow unfolding axiom is an equivalence, which is unsound over empty domains"; \
	  grep -E '^fof\(.\$$_arrow_[0-9]+.' "$$tmp/arrow_transl.p" | grep '<=>' || true; \
	  rm -f arrow_transl.vo arrow_transl.out; exit 1; \
	fi; \
	rm -f arrow_transl.out

type_sharing_transl.vo: type_sharing_transl.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	fail() { \
	  echo "$$1"; cat type_sharing_transl.out; \
	  rm -f type_sharing_transl.vo type_sharing_transl.out; exit 1; \
	}; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) type_sharing_transl.v > type_sharing_transl.out 2>&1 || \
	  fail "type_sharing_transl.v failed to compile"; \
	dep_link=$$(grep -E '^\$$_link_[0-9]+: \(\$$_type_[0-9]+ = \(\(\$$_type_[0-9]+ @ type_sharing_transl\.X\) @ type_sharing_transl\.Pi\)\)$$' type_sharing_transl.out || true); \
	[ -n "$$dep_link" ] || fail "dependent product link equation check FAILED"; \
	dep_lhs=$$(printf '%s\n' "$$dep_link" | grep -Eo '\$$_type_[0-9]+' | head -n 1); \
	dep_rhs=$$(printf '%s\n' "$$dep_link" | grep -Eo '\$$_type_[0-9]+' | sed -n 2p); \
	dep_sym=$$(grep -E '^\$$_typeof_type_sharing_transl\.dep_inst:' type_sharing_transl.out | \
	  grep -Eo '\$$_type_[0-9]+' | head -n 1); \
	[ "$$dep_lhs" = "$$dep_sym" ] || \
	  fail "the dependent link does not relate the instance's own lifted symbol"; \
	[ "$$dep_lhs" != "$$dep_rhs" ] || \
	  fail "the dependent link relates a lifted symbol to itself, so it says nothing"; \
	grep -Eq '^\$$_link_[0-9]+: !\[v_CANONICAL_0 : \$$Any\]: \(\(\(\$$_type_[0-9]+ @ v_CANONICAL_0\) = \(\(\$$_type_[0-9]+ @ v_CANONICAL_0\) @ \(type_sharing_transl\.Fam @ v_CANONICAL_0\)\)\)\)$$' type_sharing_transl.out || \
	  fail "open dependent instance link equation check FAILED"; \
	prop_link=$$(grep -E '^\$$_link_[0-9]+: \(\$$_type_[0-9]+ = \(\$$_type_[0-9]+ @ type_sharing_transl\.A\)\)$$' type_sharing_transl.out || true); \
	[ -n "$$prop_link" ] || fail "proposition-domain product link equation check FAILED"; \
	prop_lhs=$$(printf '%s\n' "$$prop_link" | grep -Eo '\$$_type_[0-9]+' | head -n 1); \
	prop_sym=$$(grep -E '^\$$_typeof_type_sharing_transl\.prop_inst:' type_sharing_transl.out | \
	  grep -Eo '\$$_type_[0-9]+' | head -n 1); \
	[ "$$prop_lhs" = "$$prop_sym" ] || \
	  fail "the Prop-domain link does not relate the instance's own lifted symbol"; \
	lam_link=$$(grep -E '^\$$_link_[0-9]+: \(\$$_lam_[0-9]+ = \(\(\$$_lam_[0-9]+ @ type_sharing_transl\.X\) @ type_sharing_transl\.gg\)\)$$' type_sharing_transl.out || true); \
	[ -n "$$lam_link" ] || fail "lambda link equation check FAILED"; \
	lam_lhs=$$(printf '%s\n' "$$lam_link" | grep -Eo '\$$_lam_[0-9]+' | head -n 1); \
	lam_rhs=$$(printf '%s\n' "$$lam_link" | grep -Eo '\$$_lam_[0-9]+' | sed -n 2p); \
	lam_inst_sym=$$(grep -E '^\$$_def_type_sharing_transl\.lam_inst:' type_sharing_transl.out | \
	  grep -Eo '\$$_lam_[0-9]+' | head -n 1); \
	lam_schema_sym=$$(grep -E '^\$$_def_type_sharing_transl\.lam_schema:' type_sharing_transl.out | \
	  grep -Eo '\$$_lam_[0-9]+' | head -n 1); \
	[ "$$lam_lhs" = "$$lam_inst_sym" ] || \
	  fail "the lambda link does not relate the instance's own lifted lambda"; \
	[ "$$lam_rhs" = "$$lam_schema_sym" ] || \
	  fail "the lambda link does not relate the schema's own lifted lambda"; \
	[ "$$lam_lhs" != "$$lam_rhs" ] || \
	  fail "the lambda link relates a lifted lambda to itself, so it says nothing"; \
	arrow_axioms=$$(grep -Ec '^\$$_arrow_[0-9]+:' type_sharing_transl.out || true); \
	type_axioms=$$(grep -Ec '^\$$_type_[0-9]+:' type_sharing_transl.out || true); \
	if [ "$$arrow_axioms" -lt 1 ] || [ "$$type_axioms" -lt 1 ]; then \
	  fail "no arrow or type unfolding axiom was emitted, so the equivalence guard is vacuous"; \
	fi; \
	if grep -E '^\$$_(arrow|type|link)_[0-9]+:' type_sharing_transl.out | \
	   awk '{ i = index($$0, "(=> @"); j = index($$0, "(<=> @"); \
	          if (j > 0 && (i == 0 || j < i)) print }' | grep -q .; then \
	  fail "a lifted-type axiom is an equivalence, which is unsound over empty domains"; \
	fi; \
	dep_dumped_link=$$(grep -E '^fof\(.\$$_link_[0-9]+., axiom, \(c_24__type__[0-9]+ = c_24__type__[0-9]+___24a2\(ctype__sharing__transl_2eX,cQs\)\)\)\.$$' \
	  "$$tmp/type_sharing_transl.p" || true); \
	[ -n "$$dep_dumped_link" ] || \
	  fail "dumped dependent product link equation check FAILED"; \
	dep_dumped_lhs=$$(printf '%s\n' "$$dep_dumped_link" | grep -Eo 'c_24__type__[0-9]+' | head -n 1); \
	dep_dumped_rhs=$$(printf '%s\n' "$$dep_dumped_link" | grep -Eo 'c_24__type__[0-9]+' | sed -n 2p); \
	dep_dumped_sym=$$(grep -F "fof('\$$_typeof_ks'," "$$tmp/type_sharing_transl.p" | \
	  grep -Eo 'c_24__type__[0-9]+' | head -n 1); \
	[ "$$dep_dumped_lhs" = "$$dep_dumped_sym" ] || \
	  fail "the dumped dependent link does not relate the goal hypothesis' own lifted type"; \
	[ "$$dep_dumped_lhs" != "$$dep_dumped_rhs" ] || \
	  fail "the dumped dependent link relates a lifted type to itself, so it says nothing"; \
	lam_dumped_link=$$(grep -E '^fof\(.\$$_link_[0-9]+., axiom, \(c_24__lam__[0-9]+ = c_24__lam__[0-9]+___24a2\(ctype__sharing__transl_2eX,cgs\)\)\)\.$$' \
	  "$$tmp/type_sharing_transl.p" || true); \
	[ -n "$$lam_dumped_link" ] || \
	  fail "dumped lambda link equation check FAILED"; \
	lam_dumped_lhs=$$(printf '%s\n' "$$lam_dumped_link" | grep -Eo 'c_24__lam__[0-9]+' | head -n 1); \
	lam_dumped_rhs=$$(printf '%s\n' "$$lam_dumped_link" | grep -Eo 'c_24__lam__[0-9]+' | sed -n 2p); \
	lam_dumped_inst=$$(grep -F "fof('lam_inst_h'," "$$tmp/type_sharing_transl.p" | \
	  grep -Eo 'c_24__lam__[0-9]+' | head -n 1); \
	lam_dumped_schema=$$(grep -F "fof('lam_schema_h'," "$$tmp/type_sharing_transl.p" | \
	  grep -Eo 'c_24__lam__[0-9]+' | head -n 1); \
	[ "$$lam_dumped_lhs" = "$$lam_dumped_inst" ] || \
	  fail "the dumped lambda link does not relate the instance hypothesis' own lifted lambda"; \
	[ "$$lam_dumped_rhs" = "$$lam_dumped_schema" ] || \
	  fail "the dumped lambda link does not relate the schema hypothesis' own lifted lambda"; \
	[ "$$lam_dumped_lhs" != "$$lam_dumped_rhs" ] || \
	  fail "the dumped lambda link relates a lifted lambda to itself, so it says nothing"; \
	scanned=$$(grep -E '^fof\(.\$$_(arrow|type|link)_[0-9]+.' "$$tmp/type_sharing_transl.p" || true); \
	printf '%s\n' "$$scanned" | grep -Fq "$$dep_dumped_link" && \
	printf '%s\n' "$$scanned" | grep -Fq "$$lam_dumped_link" || \
	  fail "the connective scan below no longer covers the link equations asserted above"; \
	equivalences=$$(printf '%s\n' "$$scanned" | \
	  awk '{ i = index($$0, " => "); j = index($$0, " <=> "); \
	         if (j > 0 && (i == 0 || j < i)) print }'); \
	if [ -n "$$equivalences" ]; then \
	  echo "a dumped lifted-type axiom is an equivalence, which is unsound over empty domains"; \
	  printf '%s\n' "$$equivalences"; \
	  rm -f type_sharing_transl.vo type_sharing_transl.out; exit 1; \
	fi; \
	rm -f type_sharing_transl.out

membership_transl.vo: membership_transl.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	fail() { \
	  echo "$$1"; cat membership_transl.out; \
	  rm -f membership_transl.vo membership_transl.out; exit 1; \
	}; \
	$(COQC) membership_transl.v > membership_transl.out 2>&1 || \
	  fail "membership_transl.v failed to compile"; \
	awk '/^membership_transl: applied typing off$$/ { exit } { print }' membership_transl.out > "$$tmp/default.out"; \
	awk 'off { print } /^membership_transl: applied typing off$$/ { off = 1 }' membership_transl.out > "$$tmp/off.out"; \
	grep -Eq '^\$$_typeof_membership_transl\.f: \(\(\$$HasType @ membership_transl\.f\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ Corelib\.Init\.Datatypes\.bool\)\)$$' "$$tmp/default.out" || \
	  fail "enum codomain: the typing axiom must be the membership, without which no premise quantifying over a function can be instantiated at it"; \
	grep -Eq '^\$$_typeof_membership_transl\.f\$$applied: .*Corelib\.Init\.Datatypes\.true' "$$tmp/default.out" || \
	  fail "enum codomain: the applied typing axiom must unfold the enum"; \
	grep -Eq '^\$$_typeof_membership_transl\.r: \(\(\$$HasType @ membership_transl\.r\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ \(\(Corelib\.Init\.Specif\.sig @ Corelib\.Init\.Datatypes\.nat\) @ \$$_lam_[0-9]+\)\)\)$$' "$$tmp/default.out" || \
	  fail "subset codomain: the typing axiom must be the membership"; \
	grep -Eq '^\$$_typeof_membership_transl\.r\$$applied: .*Corelib\.Init\.Datatypes\.O' "$$tmp/default.out" || \
	  fail "subset codomain: the applied typing axiom must unfold the subset"; \
	grep -Eq '^\$$_typeof_membership_transl\.g: \(\(\$$HasType @ membership_transl\.g\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ membership_transl\.A\)\)$$' "$$tmp/default.out" || \
	  fail "no erasable content: the typing axiom must be the bare membership, with nothing conjoined to it"; \
	grep -Eq '^\$$_typeof_membership_transl\.g\$$applied: ' "$$tmp/default.out" || \
	  fail "no erasable content: the applied typing axiom is missing"; \
	grep -Eq '^\$$_typeof_membership_transl\.f: \(\(& @ \(\(\$$HasType @ membership_transl\.f\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ Corelib\.Init\.Datatypes\.bool\)\)\) @ .*Corelib\.Init\.Datatypes\.true' "$$tmp/off.out" || \
	  fail "enum codomain, with Hammer AppliedTyping unset: the typing axiom must conjoin the membership and the unfolding"; \
	grep -Eq '^\$$_typeof_membership_transl\.r: \(\(& @ \(\(\$$HasType @ membership_transl\.r\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ \(\(Corelib\.Init\.Specif\.sig @ Corelib\.Init\.Datatypes\.nat\) @ \$$_lam_[0-9]+\)\)\)\) @ .*Corelib\.Init\.Datatypes\.O' "$$tmp/off.out" || \
	  fail "subset codomain, with Hammer AppliedTyping unset: the typing axiom must conjoin the membership and the unfolding"; \
	grep -Eq '^\$$_typeof_membership_transl\.g: \(\(\$$HasType @ membership_transl\.g\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ membership_transl\.A\)\)$$' "$$tmp/off.out" || \
	  fail "no erasable content, with Hammer AppliedTyping unset: the typing axiom must be the bare membership"; \
	! grep -Eq '^\$$_typeof_[^ ]*\$$applied: ' "$$tmp/off.out" || \
	  fail "with Hammer AppliedTyping unset no applied typing axiom may be emitted"; \
	grep -Eq '^\$$_def_membership_transl\.elt: !\[var_[0-9]+ : \$$Any\]: \(\(\(<=> @ \(\(\$$HasType @ var_[0-9]+\) @ membership_transl\.elt\)\) @ \(\(\$$HasType @ var_[0-9]+\) @ membership_transl\.A\)\)\)$$' membership_transl.out || \
	  fail "transparent leaf definition: the two memberships are convertible, so the definition axiom must be an equivalence"; \
	endo_def=$$(grep -E '^\$$_def_membership_transl\.endo:' membership_transl.out || true); \
	[ -n "$$endo_def" ] || \
	  fail "no definition axiom for the transparent product, so the implication check below is vacuous"; \
	printf '%s\n' "$$endo_def" | \
	  grep -Eq '\(=> @ \(\(\$$HasType @ var_[0-9]+\) @ membership_transl\.endo\)\)' || \
	  fail "transparent product definition: the unfolding must be stated as an implication"; \
	if printf '%s\n' "$$endo_def" | \
	   awk '{ i = index($$0, "(=> @"); j = index($$0, "(<=> @"); \
	          if (j > 0 && (i == 0 || j < i)) print }' | grep -q .; then \
	  fail "transparent product definition is an equivalence, which is unsound over empty domains"; \
	fi; \
	product_axioms=$$(grep -Ec '^\$$_(arrow|type)_[0-9]+:' membership_transl.out || true); \
	if [ "$$product_axioms" -lt 1 ]; then \
	  fail "no product unfolding axiom was emitted, so the equivalence guard is vacuous"; \
	fi; \
	if grep -E '^\$$_(arrow|type)_[0-9]+:' membership_transl.out | \
	   awk '{ i = index($$0, "(=> @"); j = index($$0, "(<=> @"); \
	          if (j > 0 && (i == 0 || j < i)) print }' | grep -q .; then \
	  fail "a product unfolding axiom is an equivalence, which is unsound over empty domains"; \
	fi; \
	grep -Eq '^membership_transl\.q_all: !\[[0-9]+_k : \$$Any\]: \(\(\(=> @ \(\(\$$HasType @ [0-9]+_k\) @ \(\(\$$_arrow @ membership_transl\.elt\) @ Corelib\.Init\.Datatypes\.bool\)\)\) @ \(membership_transl\.Q @ [0-9]+_k\)\)\)$$' membership_transl.out || \
	  fail "the premise is no longer guarded by the membership the typing axiom supplies, so the conjunct check above proves nothing"; \
	rm -f membership_transl.out

link_erasure_transl.vo: link_erasure_transl.v
	@set -e; \
	fail() { \
	  echo "$$1"; cat link_erasure_transl.out; \
	  rm -f link_erasure_transl.vo link_erasure_transl.out; exit 1; \
	}; \
	$(COQC) link_erasure_transl.v > link_erasure_transl.out 2>&1 || \
	  fail "link_erasure_transl.v failed to compile"; \
	sch_lam=$$(grep -Ec '^\$$_lam_[0-9]+: !\[v_CANONICAL_0 : \$$Any\]: \(!\[v_CANONICAL_1 : \$$Any\]: \(!\[v_CANONICAL_2 : \$$Any\]' link_erasure_transl.out || true); \
	[ "$$sch_lam" -ge 1 ] || \
	  fail "the schema lambda was not lifted at three arguments, so the arity mismatch this file pins is not being exercised"; \
	inst_lam=$$(grep -Ec '^\$$_lam_[0-9]+: !\[v_CANONICAL_0 : \$$Any\]: \(\(\(\$$_lam_[0-9]+ @ v_CANONICAL_0\) = v_CANONICAL_0\)\)$$' link_erasure_transl.out || true); \
	[ "$$inst_lam" -ge 1 ] || \
	  fail "the instance lambda's proof binder no longer erases, so the two lifts no longer differ in arity and this file proves nothing"; \
	if grep -q '\$$_link_' link_erasure_transl.out; then \
	  fail "a link equation was emitted between lifts whose binder erasure differs; it equates a value with a function and collapses application to a projection"; \
	fi; \
	rm -f link_erasure_transl.out

defterm_transl.vo: defterm_transl.v
	@set -e; \
	fail() { \
	  echo "$$1"; cat defterm_transl.out; \
	  rm -f defterm_transl.vo defterm_transl.out; exit 1; \
	}; \
	$(COQC) defterm_transl.v > defterm_transl.out 2>&1 || \
	  fail "defterm_transl.v failed to compile"; \
	grep -Fq '$$_def_defterm_transl.ltx: ![0_n : $$Any]: (![1_m : $$Any]: (((<=> @ ((defterm_transl.ltx @ 0_n) @ 1_m)) @ ((Corelib.Init.Peano.le @ (Corelib.Init.Datatypes.S @ 0_n)) @ 1_m))))' defterm_transl.out || \
	  fail "atomic Prop body: the propositional equivalence is gone; the term equation is emitted alongside it, never in place of it"; \
	grep -Fq '$$_def_defterm_transl.ltx$$term: ![0_n : $$Any]: (![1_m : $$Any]: ((((defterm_transl.ltx @ 0_n) @ 1_m) = ((Corelib.Init.Peano.le @ (Corelib.Init.Datatypes.S @ 0_n)) @ 1_m))))' defterm_transl.out || \
	  fail "atomic Prop body: no term-level definitional equation, so the two spellings of this proposition stay distinct wherever it occurs as a term"; \
	grep -Fq '$$_def_defterm_transl.conj2: ![0_P : $$Any]: (![1_Q : $$Any]: (((<=> @ ((defterm_transl.conj2 @ 0_P) @ 1_Q)) @ ((& @ 0_P) @ 1_Q))))' defterm_transl.out || \
	  fail "the connective-headed body no longer translates to a conjunction, so the check that it gets no term equation is vacuous"; \
	grep -Fq '$$_def_defterm_transl.allpos: ![0_P : $$Any]: (((<=> @ (defterm_transl.allpos @ 0_P)) @ ![1_n : $$Any]: (((=> @ (($$HasType @ 1_n) @ Corelib.Init.Datatypes.nat)) @ (0_P @ 1_n)))))' defterm_transl.out || \
	  fail "the quantified body no longer translates to a quantified formula, so the check that it gets no term equation is vacuous"; \
	grep -Fq '$$_def_defterm_transl.wfle: ![0_n : $$Any]: (![1_m : $$Any]: (((<=> @ ((defterm_transl.wfle @ 0_n) @ 1_m)) @ ((Corelib.Init.Peano.le @ 0_n) @ 1_m))))' defterm_transl.out || \
	  fail "the well-founded definition no longer unfolds to an atomic body, so its equation is excluded for some reason other than being a Fix_eq theorem"; \
	if grep -Eq '^\$$_def_defterm_transl\.(conj2|allpos|wfle)\$$term:' defterm_transl.out; then \
	  fail "a term-level definitional equation was emitted for a definition whose equation is not a conversion between terms"; \
	fi; \
	rm -f defterm_transl.out

lambda_reuse_transl.vo: lambda_reuse_transl.v
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	fail() { \
	  echo "$$1"; cat lambda_reuse_transl.out; \
	  rm -f lambda_reuse_transl.vo lambda_reuse_transl.out; exit 1; \
	}; \
	COQHAMMER_DUMP_DIR="$$tmp" timeout 120 $(COQC) lambda_reuse_transl.v > lambda_reuse_transl.out 2>&1 || \
	  fail "lambda_reuse_transl.v failed or timed out"; \
	definition_lams() { \
	  grep -F "_def_lambda_reuse_transl.$$1:" lambda_reuse_transl.out | \
	    grep -Eo '[$$]_lam_[0-9]+' || true; \
	}; \
	reuse_lams=$$(definition_lams reuse_ok); \
	[ $$(printf '%s\n' "$$reuse_lams" | grep -c .) -eq 2 ] && \
	[ $$(printf '%s\n' "$$reuse_lams" | sort -u | grep -c .) -eq 1 ] || \
	  fail "same-declaration schema instance did not reuse the schema lambda"; \
	binder_lams=$$(definition_lams reject_binder_erasure); \
	[ $$(printf '%s\n' "$$binder_lams" | sort -u | grep -c .) -eq 2 ] || \
	  fail "lambda reuse crossed a binder-erasure mismatch"; \
	context_lams=$$(definition_lams reject_context_arity); \
	[ $$(printf '%s\n' "$$context_lams" | sort -u | grep -c .) -ge 2 ] || \
	  fail "lambda reuse accepted a schema application whose translated context spine is short"; \
	grep -Eq 'rejected_schema_candidates_with_effects=[1-9][0-9]* discarded_effects=[1-9][0-9]*' \
	  lambda_reuse_transl.out || \
	  fail "the rejected schema candidate did not exercise behavioral effect rollback"; \
	seed_lam=$$(definition_lams owner_seed | head -n 1); \
	isolated_lam=$$(definition_lams owner_isolated | head -n 1); \
	[ -n "$$seed_lam" ] && [ -n "$$isolated_lam" ] && [ "$$seed_lam" != "$$isolated_lam" ] || \
	  fail "a schema registry entry was reused without availability in the current owner"; \
	seed_dump_lam=$$(grep -F "_def_lambda_reuse_transl.owner_seed'" "$$tmp/lambda-reuse-owners.p" | \
	  grep -Eo 'c_24__lam__[0-9]+' | head -n 1); \
	replay_dump_lams=$$(grep -F "_def_lambda_reuse_transl.owner_replay'" "$$tmp/lambda-reuse-owners.p" | \
	  grep -Eo 'c_24__lam__[0-9]+' || true); \
	[ -n "$$seed_dump_lam" ] && \
	[ $$(printf '%s\n' "$$replay_dump_lams" | grep -c .) -eq 2 ] && \
	[ $$(printf '%s\n' "$$replay_dump_lams" | sort -u | grep -c .) -eq 1 ] && \
	[ "$$(printf '%s\n' "$$replay_dump_lams" | head -n 1)" = "$$seed_dump_lam" ] || \
	  fail "an exact cache hit did not replay and expose the full schema bundle to its current owner"; \
	grep -Fq "_inversion_lambda_reuse_transl.replay_box'" "$$tmp/lambda-reuse-structural.p" || \
	  fail "the cross-owner lambda cache hit lost its replay_box dependency"; \
	if grep -Fq '_def_lambda_reuse_transl.owner_seed' "$$tmp/lambda-reuse-structural.p"; then \
	  fail "the structural replay check is masked by the seed owner in the final theory"; \
	fi; \
	grep -F "_def_lambda_reuse_transl.nested_replay:" lambda_reuse_transl.out | \
	  grep -Fq "lambda_reuse_transl.gv" || \
	  fail "a replayed bundle did not make the lambdas nested inside it available"; \
	grep -Fq "_inversion_lambda_reuse_transl.attr_marker'" \
	  "$$tmp/lambda-reuse-attribution-instance.p" || \
	  fail "a reusing occurrence lost the structural theory its own substitution needs"; \
	if grep -Fq "attr_marker" "$$tmp/lambda-reuse-attribution-probe.p"; then \
	  fail "a reusing occurrence's dependencies were attributed to the shared lift symbol"; \
	fi; \
	[ $$(grep -c '^_HAMMER_GOAL:' lambda_reuse_transl.out) -eq 2 ] || \
	  fail "the goal-level translations did not both run"; \
	if grep '^_HAMMER_GOAL:' lambda_reuse_transl.out | tail -n 1 | \
	     grep -Fq "lambda_reuse_transl.gw"; then \
	  fail "lift ownership recorded for one goal survived into the next one"; \
	fi; \
	rm -f lambda_reuse_transl.out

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

extraction_transl.vo: extraction_transl.v extraction_matches.vo extraction_deptypes.vo extraction_indexed.vo check-extraction-transl.sh transl-assert-lib.sh
	@set -e; \
	tmp=$$(mktemp -d); \
	trap 'rm -rf "$$tmp"' EXIT; \
	COQHAMMER_DUMP_DIR="$$tmp" $(COQC) extraction_transl.v > extraction_transl.out 2>&1 || { \
	  cat extraction_transl.out; rm -f extraction_transl.vo extraction_transl.out; exit 1; }; \
	if ! ./check-extraction-transl.sh extraction_transl.out; then \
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

clean:
	-rm -f *.vo *.glob *.out .*.aux

.PHONY: all test-no-provers test-extraction test-consistency clean
