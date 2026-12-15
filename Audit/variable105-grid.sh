#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookVariableTests
open Obligations.Audit.BookVariable Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  let cases : List (List Point) := [[],[⟨1,0⟩],[⟨1,1⟩],[⟨2,0⟩,⟨4,2⟩],[⟨3,2⟩,⟨3,2⟩],
    [⟨3,1⟩,⟨3,2⟩],[⟨4,1⟩,⟨3,1⟩],[⟨1,1⟩,⟨3,0⟩],[⟨1,0⟩,⟨2,2⟩],exampleRows]
  for paid in [:8] do
    for loss in [:9] do
      for n in [:9] do
        for charge in [0,2,10] do
          for fixed in [none,some 0,some 1,some 3,some 6] do
            for rows in cases do
              match amounts ⟨paid,loss,n,charge,fixed⟩ rows with
              | none => IO.println "-"
              | some (l,u) => IO.println s!"{l} {u}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from itertools import combinations
cases=[[],[(1,0)],[(1,1)],[(2,0),(4,2)],[(3,2),(3,2)],[(3,1),(3,2)],[(4,1),(3,1)],[(1,1),(3,0)],[(1,0),(2,2)],[(3,1),(5,3)]]
good=negative=total=0
for paid,loss,n,charge,fixed,rows in product(range(8),range(9),range(9),[0,2,10],[None,0,1,3,6],cases):
    values=set()
    if n<=paid and rows==sorted(rows) and all(t<=n for t,b in rows):
        for units in combinations(range(paid),loss):
            if any(sum(u<t for u in units)!=b for t,b in rows):continue
            if fixed is not None and sum(u<n for u in units)!=fixed:continue
            values.add(sum(u>=n for u in units)-charge)
    result=next(results).strip()
    if result=='-':
        assert not values
    else:
        lo,hi=map(int,result.split())
        assert values and set(range(lo,hi+1))==values,(paid,loss,n,charge,fixed,rows,result,values)
        good+=1
        negative+=lo<0
    total+=1
assert not list(results)
print(total,'variants',good,'admitted',negative,'include negative')
PY
