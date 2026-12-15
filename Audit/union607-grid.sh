#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookUnionTests
open Obligations.Audit.BookUnion
def main : IO Unit := do
  for x in [:5] do
    for y in [:5] do
      for a in [:5] do
        for b in [:5] do
          IO.println (if ends [x,y] a b then 1 else 0)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for x,y,a,b in product(range(5),repeat=4):
    assert int(next(results))==int(a!=b and {a,b}<={0,x,y})
assert not list(results)
print('625 Union')
PY
