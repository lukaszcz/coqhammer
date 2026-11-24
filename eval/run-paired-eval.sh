#!/usr/bin/env bash
# The paired runner: see eval/README.md, "The paired runner".
set -euo pipefail
exec python3 -B "$(dirname "${BASH_SOURCE[0]}")/tools/paired_eval.py" "$@"
