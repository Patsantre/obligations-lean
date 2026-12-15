#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDebtFormTests
open Obligations.Audit.BookDebtForm Obligations.ClaimTransfer.Formality
def main : IO Unit := do
  let levels := [Level.oral,.written,.notarial]
  for x in levels do
    for y in levels do
      for m in [Medium.oral,.paper true,.electronic true false,.electronic true true,.notarized true false,.notarized true true] do
        for good in [false,true] do
          for proof in [false,true] do
            for void in [false,true] do
              for r in [:3] do
                for k in [Knowledge.neitherKnewNorShouldKnow,.knewOrShouldKnow,.unresolved] do
                  IO.println (run (sample x y m good proof void r) k)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for x,y,m,good,proof,void,r,k in product(range(3),range(3),range(6),range(2),range(2),range(2),range(3),range(3)):
    observed=[0,1,0,1,1,2][m] if good else 0
    if observed>=max(x,y): verdict=0
    elif max(x,y)==2: verdict=1
    elif observed<y: verdict=2
    elif void: verdict=1
    else: verdict=0 if proof else 3
    effect=5 if verdict==3 else 4 if verdict else 0 if r==1 else 1+k
    got=json.loads(next(results))
    assert got==[verdict,effect],(x,y,m,good,proof,void,r,k,got,verdict,effect)
    count+=1
assert not list(results)
print('form412',count)
PY
