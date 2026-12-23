#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
audit=QHTSmooth/SquareEstimate/Audit.lean
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
lake env lean "$audit" | tee "$tmp"
python3 Scripts/audit.py "$audit" "$tmp"
