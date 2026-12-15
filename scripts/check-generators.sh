#!/usr/bin/env bash
# Exercise all entry points and check that corrupted claims are rejected.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
scripts/certify-triangle.sh --matrix 2 2 6 2 0 0.001 2.01 0 0 > "$tmp/Matrix.lean"
cmp Tests/Matrix.lean "$tmp/Matrix.lean"
pentagon=ShapeAnalysis/Applications/Pentagon
scripts/certify-triangle.sh --matrix 2 2 6 4 0 1 4 0 0 > "$tmp/PentagonMatrix.lean"
cmp "$pentagon/Matrix.lean" "$tmp/PentagonMatrix.lean"
# Reject both a corrupt mass factor and a corrupt spectral shift.
for which in D L; do
  sed "/^def $which : LDL /,/^  pivot := /s/pivot := !\\[[^,]*/pivot := ![0/" \
    "$tmp/Matrix.lean" > "$tmp/Bad.lean"
  if lake env lean -j1 -DautoImplicit=false "$tmp/Bad.lean" > "$tmp/proof.log" 2>&1; then
    echo "Accepted a corrupted $which factorization" >&2
    exit 1
  fi
  grep -q 'Tactic .decide. failed' "$tmp/proof.log"
done
if [[ ${1:-} != --full ]]; then
  echo 'Matrix generation and rejection tests passed'
  exit 0
fi
scripts/certify-triangle.sh 2 2 6 0 0 3/2 0 0.25 2 > "$tmp/P1.lean"
cmp Tests/Generated.lean "$tmp/P1.lean"
scripts/certify-triangle.sh --affine 7 2 0 0.125 2 0 0 > "$tmp/Affine.lean"
cmp Tests/Affine.lean "$tmp/Affine.lean"
scripts/certify-triangle.sh --accuracy 2 6 0 0 3/2 0 0.25 2 > "$tmp/Accuracy.lean"
cmp Tests/Accuracy.lean "$tmp/Accuracy.lean"
scripts/certify-triangle.sh --temple 8 1 2 0 0.125 2 0 0 > "$tmp/Temple.lean"
cmp Tests/Temple.lean "$tmp/Temple.lean"
scripts/certify-triangle.sh --ratios 16 2 0 0 2.01 0 0 > "$tmp/Ratios.lean"
cmp Tests/Ratios.lean "$tmp/Ratios.lean"
scripts/certify-triangle.sh --cluster --radius 0.001 12 3 2 0 0.7 1.875 0 0 > "$tmp/Cluster.lean"
cmp Tests/Cluster.lean "$tmp/Cluster.lean"
scripts/certify-triangle.sh --cluster 16 2 2 0 0.001 2.01 0 0 Scalene > "$tmp/Scalene.lean"
cmp ShapeAnalysis/Applications/ScaleneTriangle/Data.lean "$tmp/Scalene.lean"
scripts/certify-triangle.sh --cluster 10 3 4 0 1 4 0 0 Parent > "$tmp/Parent.lean"
cmp "$pentagon/Parent.lean" "$tmp/Parent.lean"
OPENBLAS_NUM_THREADS=1 julia --startup-file=no -t1 scripts/pentagon.jl > "$tmp/PentagonData.lean"
cmp "$pentagon/Data.lean" "$tmp/PentagonData.lean"
lake build ShapeAnalysis.Applications.Pentagon
scripts/certify-triangle.sh --cluster 6 2 2 0 0 2 0 0 Two > "$tmp/Two.lean"
grep -q '^namespace ShapeAnalysis.ClusterCertificate.Two$' "$tmp/Two.lean"
if scripts/certify-triangle.sh --cluster 8 3 0 0 1 0 0 1 > "$tmp/Bad.lean" 2>"$tmp/rank.log"; then
  echo 'Accepted an insufficient residual count' >&2
  exit 1
fi
grep -q 'insufficient negative directions' "$tmp/rank.log"
test ! -s "$tmp/Bad.lean"
if scripts/certify-triangle.sh --cluster --radius 1 6 2 2 0 0 2 0 0 > "$tmp/Bad.lean" 2>"$tmp/cell.log"; then
  echo 'Accepted excessive vertex motion' >&2
  exit 1
fi
grep -q 'vertex distortion must be less than one' "$tmp/cell.log"
test ! -s "$tmp/Bad.lean"
sed '0,/pivot := /s/pivot := !\[[^,]*/pivot := ![0/' "$tmp/Two.lean" > "$tmp/Bad.lean"
if lake env lean -j1 -DautoImplicit=false "$tmp/Bad.lean" > "$tmp/inertia.log" 2>&1; then
  echo 'Accepted a corrupted residual factorization' >&2
  exit 1
fi
grep -q 'Tactic .decide. failed' "$tmp/inertia.log"
scripts/certify-triangle.sh --temple 8 1 0.125 2 2 0 0 0 Reversed > "$tmp/Reversed.lean"
grep -q '^namespace ShapeAnalysis.TempleCertificate.Reversed$' "$tmp/Reversed.lean"
if scripts/certify-triangle.sh --temple 8 2 0 0 1 0 0 1 > "$tmp/Overlap.lean" 2>"$tmp/overlap.log"; then
  echo 'Accepted overlapping neighbor bounds' >&2
  exit 1
fi
grep -q 'neighbor bounds overlap' "$tmp/overlap.log"
test ! -s "$tmp/Overlap.lean"
scripts/certify-triangle.sh 2 3 8 0 0 0 2 3 0 > "$tmp/Clockwise.lean"
scripts/certify-triangle.sh --affine 19 2 -1 -1 2 -1 -1 > "$tmp/Repeated.lean"
if scripts/certify-triangle.sh 2 1 8 0 0 1 1 2 2 > "$tmp/Bad.lean" 2>"$tmp/input.log"; then
  echo 'Accepted a degenerate triangle' >&2
  exit 1
fi
grep -q 'degenerate triangle' "$tmp/input.log"
test ! -s "$tmp/Bad.lean"
sed '0,/pivot := /s/pivot := !\[[^,]*/pivot := ![0/' "$tmp/P1.lean" > "$tmp/Bad.lean"
if lake env lean -j1 -DautoImplicit=false "$tmp/Bad.lean" > "$tmp/proof.log" 2>&1; then
  echo 'Accepted a corrupted factorization' >&2
  exit 1
fi
grep -q 'Tactic .decide. failed' "$tmp/proof.log"
sed 's/^def tolerance : ℚ := .*/def tolerance : ℚ := 0/' "$tmp/Accuracy.lean" > "$tmp/Bad.lean"
if lake env lean -j1 -DautoImplicit=false "$tmp/Bad.lean" > "$tmp/accuracy.log" 2>&1; then
  echo 'Accepted a zero discretization error claim' >&2
  exit 1
fi
grep -q 'Tactic .decide. failed' "$tmp/accuracy.log"
sed 's/^def M : Moments := ⟨[0-9]*,/def M : Moments := ⟨1,/' "$tmp/Temple.lean" > "$tmp/Bad.lean"
if lake env lean -j1 -DautoImplicit=false "$tmp/Bad.lean" > "$tmp/moment.log" 2>&1; then
  echo 'Accepted a corrupted mass integral' >&2
  exit 1
fi
grep -q 'moments 8 .* = M' "$tmp/moment.log"
grep -q 'is false' "$tmp/moment.log"
echo 'Generator and rejection tests passed'
