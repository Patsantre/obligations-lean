#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBasisTests
open Obligations.Audit.BookBasis
def main : IO Unit := do
  for m in [Mode.recorded,.awaiting,.minimum] do
    for a in [0,11,12,16,38,39,40] do
      for b in [0,10,29,30,31] do
        for c in [0,12,26,27,46,68,69,70] do
          IO.println (trial m a b c allThree).length
  for a in [:16] do
    for b in [:16] do
      for c in [:16] do
        for ks in [[],[0],[1],[0,1]] do
          IO.println (simulate a b c ks)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=positive=loss=0
for awards,a,b,c in product([[16],range(12,40),[]],[0,11,12,16,38,39,40],[0,10,29,30,31],[0,12,26,27,46,68,69,70]):
    n=sum(x<=a and y<=b and x+y>=c for x,y in product(awards,range(31)))
    assert int(next(results))==n,(awards,a,b,c,n)
    count+=1
    positive+=n>0
def options(mask):
    return [divmod(i,2) for i in range(4) if (mask>>i)&1]
for a,b,c in product(range(16),repeat=3):
    for ks in [[],[0],[1],[0,1]]:
        n=sum(all(x[k]==y[k]==z[k] for k in ks)
              for x,y,z in product(*map(options,(a,b,c))))
        assert int(next(results))==n,(a,b,c,ks,n)
        count+=1
        positive+=n>0
        loss+=n>0 and (a&b&c)==0
assert next(results,None) is None
print('basis105',count,positive,loss)
PY
