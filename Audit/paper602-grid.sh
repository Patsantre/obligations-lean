#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPaperTests
open Obligations.Audit.BookPaper
def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for c in [:7] do
        for r in [:7] do
          IO.println (residual (account a b c) r)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,c,r in product(range(7),repeat=4):
    assert int(next(results))==a+b+c-b-max(0,c-r)
assert not list(results)
print('2401 Paper')
PY
