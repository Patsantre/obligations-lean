#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSharedHistoryAmounts
open Obligations.Audit.BookUnified
open Obligations.Audit.BookSharedHistory
def main : IO Unit := do
  for x in [0,20,410,412,420,421] do
    for a in [0,5,20,25,26,27,28,40,50] do
      for y in [0,20,410,412,420,421] do
        for b in [0,5,20,25,26,27,28,40,50] do
          for rows in [[[⟨x,a⟩],[⟨y,b⟩]],[[⟨x,a⟩,⟨y,b⟩]],[[⟨x,a⟩],[⟨y,b⟩],[⟨420,30⟩]]] do
            match review rows with
            | none => IO.println "[0]"
            | some ok => IO.println ((if ok then 2 else 1 : Int) :: solutions (pool rows))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
counts=[0,0,0]
def path(xs):
    n=v=0
    for u,w in xs+[(450,50)]:
        if not v<=w<=v+u-n: return False
        n,v=u,w
    return True
values=([0,20,410,412,420,421],[0,5,20,25,26,27,28,40,50])
for x,a,y,b in product(*values,*values):
    p,q=(x,a),(y,b)
    for rows in [[[p],[q]],[[p,q]],[[p],[q],[(420,30)]]]:
        if max(x,y)>420 or not all(map(path,rows)): expected=0
        else: expected=1+int(path(sorted(sum(rows,[]))))
        result=json.loads(next(results))
        amounts=sorted([d for d in range(31) if path(sorted(sum(rows,[])+[(420,50-d)]))]) if expected else []
        assert result[0]==expected and sorted(result[1:])==amounts,(rows,expected,result,amounts)
        counts[expected]+=1
assert not list(results) and min(counts)>0
print("shared105",sum(counts),counts)
PY
