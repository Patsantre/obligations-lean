#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRepairTests
open Obligations.Audit.BookRepair
def main : IO Unit := do
  for a in [1:11] do
    for b in [:a+1] do
      for n in [:11] do
        for r in [:a+1] do
          IO.println [((run a b n r true).toOption.getD 999),((run a b n r false).toOption.getD 999),
            (resolve a b n r none).getD 999]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
total=ambiguous=0
for a in range(1,11):
    for b,n,r in product(range(a+1),range(11),range(a+1)):
        x=max(0,b+n-r)
        y=max(0,b-r)+n
        assert json.loads(next(results))==[x,y,x if x==y else 999],(a,b,n,r)
        total+=1
        ambiguous+=x!=y
assert not list(results)
print(total,'repairs,',ambiguous,'require allocation')
PY
