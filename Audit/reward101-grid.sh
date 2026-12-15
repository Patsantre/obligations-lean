#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRewardTests
open Obligations.Audit.BookReward
def main : IO Unit := do
  for k in [Kind.reward,.expenses] do
    for a in [:3] do
      for b in [:3] do
        for c in [:3] do
          for s in [:3] do
            for x in [:3] do
              for y in [:3] do
                for z in [:3] do
                  for xs in [[],[1],[2],[1,2],[0,2,1,1]] do
                    IO.println (trial k a b c s x y z xs)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=positive=0
for k,a,b,c,s,x,y,z,xs in product(range(2),*([range(3)]*7),[[],[1],[2],[1,2],[0,2,1,1]]):
    candidates=set(xs)-{0}
    expected=[]
    if a<=b<=c<=s and s>=2 and x==2:
        for i in candidates:
            if [0,y,z][i]==2 and all([0,y,z][j]==1 for j in candidates-{i}):
                expected.append(i)
    assert json.loads(next(results))==expected,(k,a,b,c,s,x,y,z,xs)
    count+=1
    positive+=bool(expected)
assert not list(results)
print('reward101',count,'positive',positive)
PY
