#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRemitTests
open Obligations.Audit.BookRemit Obligations.ClaimTransfer
def main : IO Unit := do
  for r in [CollectionRule.all,.retain,.deduct 3,half,.fraction 2 3 (by decide) (by decide)] do
    for a in [:5] do
      for b in [:5] do
        for c in [:5] do
          for d in [:5] do
            for f in [:4] do
              let lots := [item a b f,item c d 1]
              IO.println [bound r (fun _ => 0) lots,bound r AtOld.possibleAssigned lots]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for rule in [lambda x:x,lambda x:0,lambda x:max(0,x-3),lambda x:x//2,lambda x:2*x//3]:
    for a,b,c,d,f in product(range(5),range(5),range(5),range(5),range(4)):
        possible={max(0,rule(a+i)-f)+max(0,rule(c+j)-1) for i in range(b+f+1) for j in range(d+2)}
        l,h=json.loads(next(results))
        assert possible==set(range(l,h+1))
assert not list(results)
print('12500 pairs of receipts, five rules')
PY
