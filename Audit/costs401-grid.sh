#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCostsTests
open Obligations.Audit.BookCosts
def main : IO Unit := do
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        for d in [:5] do
          for i in [:4] do
            for j in [:4] do
              let xs : List Expense := [⟨a,b⟩,⟨c,d⟩]
              let u := ledger (rises xs) i j
              let v := ledger (net xs) i j
              IO.println [u.solidary.remaining,u.excess,v.solidary.remaining,v.excess]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
hidden=gap=0
for a,b,c,d,i,j in product(*([range(5)]*4+[range(4)]*2)):
    s=max(a-b,0)+max(c-d,0)-i-j
    t=max(a+c-b-d,0)-i-j
    assert json.loads(next(results))==[max(s,0),max(-s,0),max(t,0),max(-t,0)]
    gap+=s!=t
    hidden+=s!=t and s<=0
assert not list(results)
print('10000 comparisons,',gap,'different,',hidden,'masked by advances')
PY
