#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSecondaryTests
open Obligations.Audit.BookSecondary
def main : IO Unit := do
  for i in [:36] do
    for j in [:36] do
      let a := i*10000
      let b := j*10000
      IO.println [((read a b false).toOption.getD 999),((read a b true).toOption.getD 999)]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b in product(range(36),repeat=2):
    possible={max(0,30-a-b+o)*10000 for o in range(min(a,b)+1)}
    assert json.loads(next(results))==[min(possible),max(possible)]
assert not list(results)
print('1296 pairs, 2592 positions')
PY
