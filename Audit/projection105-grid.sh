#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookProjectionVerdict
open Obligations.Audit.BookProjection
def main : IO Unit := do
  for i in [:4] do
    for j in [:4] do
      for n in [:i+j+1] do
        for l in [:5] do
          for h in [l:5] do
            for extra in [:2] do
              for p in [false,true] do
                for f in [false,true] do
                  for link in [false,true] do
                    let e : Example := ⟨i,j,n,⟨3,l,h,extra⟩,p,f,link⟩
                    let ps := trial e
                    let codes := ps.map fun row =>
                      ((row true).map Nat.succ).getD 0 * 10 + ((row false).map Nat.succ).getD 0
                    let status := match classify ps [true,false] (fun _ => false) with
                      | .conflict => 0
                      | .unique => 1
                      | .multiple => 2
                    IO.println (status :: codes)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

count=0
statuses=[0,0,0]
for i,j in product(range(4),repeat=2):
    for n in range(i+j+1):
        for l in range(5):
            for h in range(l,5):
                for extra,p,f,link in product(range(2),repeat=4):
                    candidates=range(min(l,3),min(h+extra,3)+1) if f else [None]
                    pairs=set()
                    for x in candidates:
                        first=min(i,n) if p else None
                        second=n-first if p else None
                        if f and link:
                            if first is not None and x!=first:continue
                            first=x
                        pairs.add((first,second))
                    status,*codes=json.loads(next(results))
                    actual={((a//10)-1 if a>=10 else None,a%10-1 if a%10 else None) for a in codes}
                    one=len(pairs)==1 and None not in next(iter(pairs))
                    assert pairs==actual and status==(0 if not pairs else 1 if one else 2),(i,j,n,l,h,extra,p,f,link,pairs,codes,status)
                    statuses[0 if not pairs else 1 if one else 2]+=1
                    count+=1
assert next(results,None) is None
print("projection105",count,*statuses)
PY
