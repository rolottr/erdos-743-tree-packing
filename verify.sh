#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

sha256sum --check --strict --quiet SHA256SUMS
python3 checks/audit.py sources
python3 checks/audit.py finite
lean --version
lake build
python3 checks/audit.py axioms
sha256sum --check --strict --quiet SHA256SUMS
echo "PASS Erdős #743"
