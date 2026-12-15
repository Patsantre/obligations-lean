#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookJointAmountsCheck
open Obligations Obligations.Audit.BookJointAmounts
def main : IO Unit := do
  let values := [0,399,400,401,449,450,451,499,500,501]
  for a in values do
    for b in values do
      for c in values do
        IO.println (run a b c)
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        for x in [:4] do
          for y in [:4] do
            let k := fun j : Source =>
              let i := match j with | .first => 0 | .second => x | .third => y
              Obligations.Audit.SuretyConsistency.FilingBounds.mk 4 i i 1
            IO.println (compute (requirements a b c) k inputs)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
vals=[0,399,400,401,449,450,451,499,500,501]
count=passed=0
worlds=list(product(range(2),repeat=3))
def works(lo,hi,trigger,key,domains):
    distinct=sorted(set(key))
    for amounts in product(*(domains[k] for k in distinct)):
        values=dict(zip(distinct,amounts))
        a,b,c=[values[i] for i in key]
        if a>hi or b<lo: continue
        if any(u and (not u or not v) and (v if c<trigger else w) for u,v,w in worlds):
            return True
    return False
for a,b,c in product(vals,repeat=3):
    ok=works(a,b,c,(0,0,0),[range(400,501)])
    assert json.loads(next(results))==ok,(a,b,c,ok)
    passed+=ok
    count+=1
for a,b,c,x,y in product(range(5),range(5),range(5),range(4),range(4)):
    ok=works(a,b,c,(0,x,y),[range(i,i+2) for i in range(4)])
    assert json.loads(next(results))==ok,(a,b,c,x,y,ok)
    passed+=ok
    count+=1
assert not list(results)
print('choicesum105',count,passed)
PY
