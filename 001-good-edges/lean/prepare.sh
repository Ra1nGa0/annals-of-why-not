#!/usr/bin/env bash
# Download only the Mathlib cache needed by the imports in Core.lean.
set -euo pipefail
cd "$(dirname "$0")"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake update
mapfile -t sources < <(awk '/^import Mathlib\./ {print $2}' Core.lean)
lake exe cache get "${sources[@]}"
