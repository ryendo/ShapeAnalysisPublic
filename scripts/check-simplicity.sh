#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
scripts/check-specgeo.sh
app=ShapeAnalysis/Applications/TriangleSimplicity
lake build TriangleSimplicity
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -j1 -DautoImplicit=false "$app/Tests/Audit.lean" > "$report"
diff -u "$app/evidence/Audit.txt" "$report"
echo 'The types, axiom audit and rejection tests match the reference.'
