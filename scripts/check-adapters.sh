#!/usr/bin/env bash
# Run from the repository root with lake env.
set -euo pipefail
cases=(Tests/Contracts.lean Tests/Matrix.lean ShapeAnalysis/Applications/Pentagon/Matrix.lean Tests/Schrodinger.lean Tests/WaterGeometry.lean)
if [[ ${1:-} == --full ]]; then
  shift
  cases=(Tests/*.lean)
fi
for src in "${cases[@]}" "$@"; do
  printf 'Checking %s\n' "$src"
  lean -j1 -DautoImplicit=false "$src"
done
