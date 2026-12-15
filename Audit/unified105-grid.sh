#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookUnifiedSolve
open Obligations.Audit.BookUnified
def main : IO Unit := do
  for x in [0,30,380,400,410,420,421] do
    for a in [0,10,20,25,30,40,50,51] do
      for y in [0,30,380,400,410,420,421] do
        for b in [0,10,20,25,30,40,50,51] do
          let points : List Obligations.Audit.BookBeneficiary.Point := [⟨x,a⟩,⟨y,b⟩]
          IO.println s!"{solutions points}|{(solve points).getD (-1)}|{(lateRows points).length}|{(conflicts points).length}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
good=0
for x,a,y,b in product([0,30,380,400,410,420,421],[0,10,20,25,30,40,50,51],repeat=2):
    vals,w,l,c=next(results).split('|')
    base=[(0,0),(x,a),(y,b),(450,50)]
    def valid(d):
        rows=sorted(base+[(420,50-d)])
        return x<=420 and y<=420 and all(0<=q-p<=j-i for (i,p),(j,q) in zip(rows,rows[1:]))
    expected=[d for d in range(30,-1,-1) if valid(d)]
    assert json.loads(vals)==expected,(x,a,y,b,vals,expected)
    assert int(l)==(x>420)+(y>420)
    assert int(c)==sum(p>q+max(0,i-j) for (i,p),(j,q) in product(base,repeat=2))
    assert bool(expected)==(int(l)+int(c)==0)
    if not expected:
        assert int(w)==-1
    if expected:
        assert int(w)==max(expected)
        good+=1
assert not list(results)
print('3136 histories, 97216 candidates,',good,'admitted,',3136-good,'rejected')
PY
