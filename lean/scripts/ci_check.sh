#!/usr/bin/env bash
# ProofComplexityLean — CI wrapper running the release gate.
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
exec bash "$project_dir/scripts/check.sh" --final
