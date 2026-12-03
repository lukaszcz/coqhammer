# input files
FFILES=$(shell find problems/ -name "*.v" | sort -R)
OFILES=$(patsubst problems/%.v,problems/%.vo,$(FFILES))
# Conditional, so that the -coqlib flag `evaluate.sh library` exports for the
# `_installs/current` prefix survives: a plain `COQFLAGS=` would override the
# environment and silently evaluate against the active switch instead.
COQFLAGS ?=
COQC=rocq c $(COQFLAGS) $(shell find problems/ -name "*.conf" -exec cat {} + | tr "\n" " ")
COMPILE_SUPERVISOR ?= tools/rocq-compile-supervisor.sh
COMPILE_TIMEOUT ?= 600
COMPILE_TIMEOUT_GRACE ?= 10
COMPILE_PHASE ?= compile
SUPERVISED_COQC=$(COMPILE_SUPERVISOR) --timeout "$(COMPILE_TIMEOUT)" \
	--grace "$(COMPILE_TIMEOUT_GRACE)" --phase "$(COMPILE_PHASE)"
# Each Rocq recipe names the phase the grid harness reports for it, so that a
# timeout on the direct `make`, `check.sh`, `gen-atp.sh`, `run-reconstr.sh` and
# `run-prove.sh` path is as diagnosable as one inside a grid. A COMPILE_PHASE=
# on the command line -- what grid-checkpoint-lib.sh passes -- still wins.
problems/%.vo: COMPILE_PHASE = init
logs/check/%.log: COMPILE_PHASE = check
logs/atp/%.log: COMPILE_PHASE = gen-atp
logs/reconstr/%.log: COMPILE_PHASE = reconstruction
logs/prove/%.log: COMPILE_PHASE = prove

all:
	@echo "See README on how to invoke make."

# The tests, and the tools they start, write no bytecode beside the tools.
test-%: export PYTHONDONTWRITEBYTECODE := 1

test-prepare-corpus:
	python3 -B tests/test_insert_committed_preamble.py

test-grid-engine:
	bash tests/test_grid_engine.sh

test-rebuild-config:
	bash tests/test_rebuild_config.sh

test-compile-supervisor:
	bash tests/test_compile_supervisor.sh

test-atp-makefile:
	bash tests/test_atp_makefile.sh

test-premise-grid-spec:
	bash tests/test_premise_grid_spec.sh

test-confirmation-option-probe:
	bash tests/test_confirmation_option_probe.sh

test-premise-summarizer:
	python3 -B tests/test_summarize_premise_screening.py

test-install-external-libs:
	bash tests/test_install_external_libs.sh

test-replay-candidates:
	bash tests/test_replay_candidates.sh

test-curate-consistency-lemmas:
	bash tests/test_curate_consistency_lemmas.sh

test-classify-contradictory:
	python3 -B tests/test_classify_contradictory.py

test-keep-hooks:
	python3 -B tests/test_keep_hooks.py

test-paired-eval:
	python3 -B tests/test_paired_eval.py

test-summarize-paired:
	python3 -B tests/test_summarize_paired.py

test-compare-inversions:
	python3 -B tests/test_compare_inversions.py

test-summarize-kinds:
	python3 -B tests/test_summarize_kinds.py

test-goal-census:
	python3 -B tests/test_goal_census.py

# The checks of canon-rules.py of tests/plugin, which reads the modules of
# tools/, on problems written by hand: no Rocq and no prover.
test-canon-rules:
	bash ../tests/plugin/test-canon-rules.sh

test: test-prepare-corpus test-grid-engine test-rebuild-config \
      test-compile-supervisor test-atp-makefile test-premise-grid-spec \
      test-confirmation-option-probe test-premise-summarizer \
      test-install-external-libs test-replay-candidates \
      test-curate-consistency-lemmas test-classify-contradictory \
      test-keep-hooks test-paired-eval test-summarize-paired test-goal-census \
      test-compare-inversions test-summarize-kinds test-canon-rules

init: $(OFILES)
problems/%.vo: problems/%.v
	@mkdir -p logs/init
	$(SUPERVISED_COQC) --source "$<" -- $(COQC) "$<" \
		> logs/init/`basename "$@" .vo`.log 2>&1

check: $(patsubst problems/%.v,logs/check/%.log,$(FFILES))
logs/check/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(SUPERVISED_COQC) --source "$<" -- $(COQC) "$<" > "$@" 2>&1

atp: $(patsubst problems/%.v,logs/atp/%.log,$(FFILES))
logs/atp/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(SUPERVISED_COQC) --source "$<" -- $(COQC) "$<" > "$@" 2>&1

reconstr: $(patsubst problems/%.v,logs/reconstr/%.log,$(FFILES))
logs/reconstr/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(SUPERVISED_COQC) --source "$<" -- $(COQC) "$<" > "$@" 2>&1

prove: $(patsubst problems/%.v,logs/prove/%.log,$(FFILES))
logs/prove/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(SUPERVISED_COQC) --source "$<" -- $(COQC) "$<" > "$@" 2>&1

clean-vo:
	rm -f $(OFILES)

clean: clean-vo
	rm -rf logs coqhammer.opt check.log gen_atp.log
	$(MAKE) -C tools clean

clean-problems: clean-vo
	rm -f $(patsubst problems/%.v,problems/.%.aux,$(FFILES))
	rm -f $(patsubst problems/%.v,problems/%.v.bak,$(FFILES))
	rm -f $(patsubst problems/%.v,problems/%.glob,$(FFILES))

.PHONY: clean clean-vo clean-problems test test-prepare-corpus test-grid-engine \
        test-rebuild-config test-compile-supervisor test-atp-makefile test-premise-grid-spec \
        test-confirmation-option-probe \
        test-premise-summarizer test-install-external-libs \
        test-replay-candidates test-curate-consistency-lemmas \
        test-classify-contradictory test-keep-hooks test-paired-eval test-summarize-paired \
        test-goal-census test-compare-inversions test-summarize-kinds \
        test-canon-rules check atp reconstr prove init all
