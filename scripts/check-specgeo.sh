#!/usr/bin/env bash
# Check the in-tree spectral library before running the continuous examples.
set -euo pipefail
cd "$(dirname "$0")/.."
for file in SpectralGeometry.lean SpecGeo/{Variational,Forms,Translation,Dirichlet}.lean; do
  if [[ ! -f "$file" ]]; then
    echo "Missing repository source: $file" >&2
    exit 1
  fi
done
