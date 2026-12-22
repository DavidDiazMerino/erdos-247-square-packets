#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 H/carries.py | diff -u H/counts.csv -
for k in I J; do python3 "$k/audit.py" | diff -u "$k/audit.csv" -; done
python3 modular.py | diff -u modular.csv -
echo 'All four finite checks reproduced.'
