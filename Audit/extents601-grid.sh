#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookExtentsTests
open Obligations.Audit.BookExtents
def main : IO Unit := do
  for n in [:10] do
    for a in [:10] do
      for b in [:10] do
        for d in [false,true] do
          match units n a b d with
          | .ok v => IO.println v
          | .error .scope => IO.println 99
          | _ => throw (IO.userError "unexpected")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for n,a,b,d in product(range(10),range(10),range(10),range(2)):
    assert int(next(results))==(b-a if a<=b<=n and (d or (a,b)==(0,n)) else 99)
assert not list(results)
print('2000 Extents')
PY
