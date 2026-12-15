#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBoundaryTests
open Obligations.Audit.BookBoundary
def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for k in [:7] do
        for x in [:7] do
          for y in [:7] do
            IO.println (solve a b k x y).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ok=0
for a,b,k,x,y in product(range(7),repeat=5):
    answer=any(a<=min([k]+extra)<b for extra in [[],[x],[y],[x,y]])
    assert int(next(results))==answer
    ok+=answer
assert not list(results)
print('16807 cases,',ok,'coherent')
PY
