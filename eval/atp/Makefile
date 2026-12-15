#
# ATP evaluation
#
# See README for details.
#

# input files
FFILES=$(shell find i/f/ -type f -name "*.p" | sort -R)

# timeout (in seconds)
TIM=30

# Grace period (in seconds) for the external htimeout backstop.  Each prover is
# given TIM as its own deadline; killing it at exactly TIM races with the status
# line it writes on expiry, which loses the result and leaves an empty output.
# Only the backstop for a wedged process moves; no prover's search budget grows.
KILLTIM=$$(($(TIM) + 5))

# extra cvc5 options, e.g. make cvc5 CVC5_OPTS=--enum-inst
CVC5_OPTS=

all: eprover vampire z3 cvc5

eprover: $(patsubst i/f/%,o/eprover/%,$(FFILES))
o/eprover/%: i/f/%
	@mkdir -p `dirname "$@"`
	@eprover -s --cpu-limit=$(TIM) --auto-schedule -R --print-statistics -p --tstp-format "$<"  | grep "file[(]'\|# SZS" > "$@"

vampire: $(patsubst i/f/%,o/vampire/%,$(FFILES))
o/vampire/%: i/f/%
	@mkdir -p `dirname "$@"`
	@htimeout $(KILLTIM) vampire --mode casc -t $(TIM) --proof tptp --output_axiom_names on "$<" | grep "file[(]'\|% SZS" > "$@"

z3: $(patsubst i/f/%,o/z3/%,$(FFILES))
o/z3/%: i/f/%
	@mkdir -p `dirname "$@"`
	@htimeout $(KILLTIM) z3_tptp -c -t:$(TIM) "-file:$<" > "$@"

# CVC5 reads the SMT-LIB twin of each problem.  Its status line, or on --tlimit
# expiry the timeout notice it prints to stderr, is rewritten to the SZS status
# the rest of the harness reads; the unsat core lines from "(" on are kept as is.
cvc5: $(patsubst i/f/%,o/cvc5/%,$(FFILES))
o/cvc5/%.p: i/f/%.smt2
	@mkdir -p `dirname "$@"`
	@htimeout $(KILLTIM) cvc5 --tlimit=$$(($(TIM) * 1000)) --dump-unsat-cores $(CVC5_OPTS) "$<" 2>&1 | sed -e '/^(/,$$!{' -e 's/^unsat$$/% SZS status Theorem/' -e 's/^sat$$/% SZS status CounterSatisfiable/' -e 's/^unknown$$/% SZS status GaveUp/' -e 's/^cvc5 interrupted by timeout\.$$/% SZS status Timeout/' -e '}' > "$@"
