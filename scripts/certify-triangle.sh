#!/usr/bin/env bash
# Writes only the checked Lean source to stdout.
set -euo pipefail
cd "$(dirname "$0")/.."
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
if [[ ${1:-} != --matrix ]]; then
  scripts/check-specgeo.sh
fi
generator=triangle.jl
if [[ ${1:-} == --affine ]]; then
  shift
  generator=affine.jl
elif [[ ${1:-} == --accuracy ]]; then
  shift
  generator=accuracy.jl
elif [[ ${1:-} == --derivatives ]]; then
  shift
  generator=derivatives.jl
elif [[ ${1:-} == --cluster ]]; then
  shift
  generator=cluster.jl
elif [[ ${1:-} == --temple ]]; then
  shift
  generator=temple.jl
elif [[ ${1:-} == --ratios ]]; then
  generator=temple.jl
fi
OPENBLAS_NUM_THREADS=1 julia --startup-file=no -t1 "scripts/$generator" "$@" > "$temp/Triangle.lean"
lake env lean -j1 -DautoImplicit=false "$temp/Triangle.lean" >&2
cat "$temp/Triangle.lean"
