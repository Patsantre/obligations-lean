#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookZeroBaseCase
open Obligations.Audit.BookMixedRisk
def main : IO Unit := do
  for business in [false,true] do
    for careful in [false,true] do
      for why in [shared,omitted,.increasedLoss yes yes,.sharedBreach no yes yes] do
        for base in [0,1,3] do
          for stated in [0,1,3] do
            for left in [0,1,4] do
              for paid in [0,1,5] do
                for atDay in [3,4,7,8] do
                  for mode in [false,true] do
                    IO.println (Obligations.Audit.BookZeroBase.run mode business careful why base stated left paid atDay)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
import json
def expect(b,c,r,n,s,l,p,t,strict):
    if c and not b:return [0,0,0,0]
    if t<4:return [3]
    if n==0:
        if strict and t<=7 and (s or l):return [1]
        return [0,0,0,0]
    if t>7:
        if r!=3:return [2]
        l=n
    elif s!=n or l>n or (r==0 and l==n) or (r==3 and l!=n):return [1]
    return [0,n-l,max(0,l-p),int(l>p)]
rows=iter(open(sys.argv[1]))
changed=count=0
for z in product(range(2),range(2),range(4),[0,1,3],[0,1,3],[0,1,4],[0,1,5],[3,4,7,8]):
    got=[json.loads(next(rows)) for _ in range(2)]
    assert got==[expect(*z,m) for m in range(2)],(z,got,[expect(*z,m) for m in range(2)])
    changed+=got[0]!=got[1]
    count+=1
assert next(rows,None) is None and count==5184 and changed==576
print('zero5184 5184',changed,'changed')
PY
