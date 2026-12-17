#!/usr/bin/env bash
# Run with lake env bash verify.sh, or an existing Lean + Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Run lake env bash verify.sh from the Lean directory}"
echo 'Rebuilding all proof modules into a fresh temporary directory'
lean --version
b="$(mktemp -d)"
trap 'rm -f -- "$b"/*.olean "$b"/audit.txt; rmdir -- "$b"' EXIT
export LEAN_PATH="$b:$LEAN_PATH"
for m in Core Graph Cyclic Energy Rectangle Levels Exact Potential Cover Estimates Aggregate GoodEdges; do
  echo "Checking $m.lean"
  lean -DwarningAsError=true -o "$b/$m.olean" "$m.lean"
done
echo 'Statements and transitive axioms'
lean --trust=0 -DwarningAsError=true Audit.lean | tee "$b/audit.txt"
python3 - "$b/audit.txt" <<'PY'
import re,sys
s = open(sys.argv[1], encoding="utf-8").read()
for name in ("theorem_one","theorem_two","exact_range","eighteen","thirtyFour","sixtySix","example8196"):
    m = re.search(r"'GoodEdges\."+name+r"' depends on axioms:\s*\[([^\]]*)\]", s)
    if m is None or set(a.strip() for a in m[1].split(',')) != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"Unexpected axiom set for {name}")
print("All 7 axiom lists match the standard set.")
PY
lean --run Replay.lean
echo 'PASS'
