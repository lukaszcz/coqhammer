"""The SZS status lines of prover outputs, as the evaluation tools read them."""

from __future__ import annotations

import re

# The statuses of an output the plugin replays, as the word after "SZS
# status" names them: szs_success_statuses of src/plugin/atp_names.ml, and
# SZS_REPLAY_STATUSES of grid-checkpoint-lib.sh.
REPLAY_STATUSES = ("Theorem", "ContradictoryAxioms")
# The statuses of an ATP success.  Each is also a refutation of a
# false-conjecture consistency problem.
ATP_SUCCESS_STATUSES = (*REPLAY_STATUSES, "Unsatisfiable")


def szs_status_line_re(status: str) -> str:
    """A status line naming STATUS (a regex), in the grammar of
    SZS_STATUS_LINE_RE in grid-checkpoint-lib.sh, which is that of the plugin's
    reader: an optional "#" or "%" in the first column, then the blank-separated
    words "SZS status STATUS"."""
    return rf"^[#%]?[ \t\r]*SZS[ \t\r]+status[ \t\r]+({status})(?:[ \t\r]|$)"


# Any status line; group 1 is its status.
SZS_STATUS_RE = re.compile(szs_status_line_re("[A-Za-z]+"), re.M)
# A line refuting a false-conjecture consistency problem: a status line of
# an ATP success or an SMT solver's bare "unsat", as CONSISTENCY_HIT_RE in
# grid-checkpoint-lib.sh reads them.
CONSISTENCY_HIT_RE = re.compile(
    szs_status_line_re("|".join(ATP_SUCCESS_STATUSES)) + "|^unsat$", re.M
)
