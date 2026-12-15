#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
(cd vendor/intval2lean && sha256sum --check --quiet SHA256SUMS)
python3 scripts/generate-api.py --check
python3 scripts/check-readme.py
case "${1:-}" in
  "") lake build
      lake env bash scripts/check-adapters.sh ;;
  --full) scripts/check-specgeo.sh
          lake build ShapeAnalysisAll Intval2Lean TriangleSimplicity.Theorem
          lake env bash scripts/check-adapters.sh --full ;;
  *) echo 'Usage: scripts/ci.sh [--full]' >&2; exit 2 ;;
esac
