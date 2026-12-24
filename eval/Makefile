# input files
FFILES=$(shell find problems/ -name "*.v" | sort -R)
OFILES=$(patsubst problems/%.v,problems/%.vo,$(FFILES))
# Conditional, so that the -coqlib flag `evaluate.sh library` exports for the
# `_installs/current` prefix survives: a plain `COQFLAGS=` would override the
# environment and silently evaluate against the active switch instead.
COQFLAGS ?=
COQC=rocq c $(COQFLAGS) $(shell find problems/ -name "*.conf" -exec cat {} + | tr "\n" " ")
# The limit of a compilation in seconds, unless COMPILE_TIMEOUT is set: 600, and
# where the hook works on the goals GOAL_TIME more for each goal of the file: the
# time that replays of 50 prover outputs take at 46 each (see run-configs.py), or
# 60 to generate the problems of a goal, which takes about 7.
GOAL_TIME=2300
logs/atp/%.log: GOAL_TIME=60
LIMIT=$(dir $(firstword $(MAKEFILE_LIST)))tools/limit.sh
LIMITED_COQC=$(LIMIT) $(or $(COMPILE_TIMEOUT),600) $(COQC)
LIMITED_HOOK=$(LIMIT) $(or $(COMPILE_TIMEOUT),$(shell \
  expr 600 + $(GOAL_TIME) \* $$(grep -c hammer_hook "$<"))) $(COQC)

all:
	@echo "See README on how to invoke make."

test-prepare-corpus:
	python3 tests/test_insert_committed_preamble.py

test-rebuild-config:
	bash tests/test_rebuild_config.sh

test-limit:
	bash tests/test_limit.sh

test-atp-makefile:
	bash tests/test_atp_makefile.sh

test-check-consistency:
	python3 tests/test_check_consistency.py

test-run-configs:
	python3 tests/test_run_configs.py

test: test-prepare-corpus test-rebuild-config test-limit \
      test-atp-makefile test-check-consistency test-run-configs

init: $(OFILES)
problems/%.vo: problems/%.v
	@mkdir -p logs/init
	$(LIMITED_COQC) "$<" > logs/init/`basename "$@" .vo`.log 2>&1

check: $(patsubst problems/%.v,logs/check/%.log,$(FFILES))
logs/check/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(LIMITED_COQC) "$<" > "$@" 2>&1

atp: $(patsubst problems/%.v,logs/atp/%.log,$(FFILES))
logs/atp/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(LIMITED_HOOK) "$<" > "$@" 2>&1

reconstr: $(patsubst problems/%.v,logs/reconstr/%.log,$(FFILES))
logs/reconstr/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(LIMITED_HOOK) "$<" > "$@" 2>&1

prove: $(patsubst problems/%.v,logs/prove/%.log,$(FFILES))
logs/prove/%.log: problems/%.v
	@mkdir -p `dirname "$@"`
	$(LIMITED_HOOK) "$<" > "$@" 2>&1

clean-vo:
	rm -f $(OFILES)

clean: clean-vo
	rm -rf logs coqhammer.opt check.log gen_atp.log
	$(MAKE) -C tools clean

clean-problems: clean-vo
	rm -f $(patsubst problems/%.v,problems/.%.aux,$(FFILES))
	rm -f $(patsubst problems/%.v,problems/%.v.bak,$(FFILES))
	rm -f $(patsubst problems/%.v,problems/%.glob,$(FFILES))

.PHONY: clean clean-vo clean-problems test test-prepare-corpus \
        test-rebuild-config test-limit test-atp-makefile \
        test-check-consistency test-run-configs \
        check atp reconstr prove init all
