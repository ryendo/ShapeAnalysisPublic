#!/usr/bin/env bash
# Check the external source snapshot without copying it into the repository.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -f .lake/specgeo/SpectralGeometry.lean ]]; then
  echo 'The optional SpecGeo sources are missing. See docs/integration.md.' >&2
  exit 1
fi
cd .lake/specgeo
export LC_ALL=C
expected=4f66c5e3e3429300ca206231de5f5fca0a3a62c3e0937eae0811eb52de9526e3
actual=$(cat SpectralGeometry.lean Papers/*.lean | sha256sum)
if [[ ${actual%% *} != "$expected" ]]; then
  echo 'This SpecGeo source snapshot does not match the supported revision.' >&2
  exit 1
fi
