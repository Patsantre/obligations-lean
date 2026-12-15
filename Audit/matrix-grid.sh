#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookMatrixTests
open Obligations.Audit.BookMatrix

def triple (a b c : Nat) : Vector 3 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

def sides : List (Fin 3) := [0,1,2]

def main : IO Unit := do
  for s in [:7] do
    for a in [:s+1] do
      for b in [:s-a+1] do
        let r := triple a b (s-a-b)
        for x in [:s+1] do
          for y in [:s-x+1] do
            let c := triple x y (s-x-y)
            let d : Data 3 3 := ⟨r,c,fun _ _ => 0⟩
            let w := build 3 r c
            let mut cells := []
            for i in sides do
              for j in sides do
                cells := cells ++ [s!"{w i j},{lower d i j},{upper d i j}"]
            IO.println (String.intercalate " " cells)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
def distribute(s,n):
    if n==1:
        yield (s,)
        return
    for x in range(s+1):
        for rest in distribute(s-x,n-1):
            yield (x,*rest)
cases=plans=cells=unique=0
for s in range(7):
    groups=defaultdict(set)
    for w in distribute(s,9):
        r=tuple(sum(w[3*i:3*i+3]) for i in range(3))
        c=tuple(sum(w[j::3]) for j in range(3))
        groups[r,c].add(w)
        plans+=1
    for r,c in product(distribute(s,3),repeat=2):
        options=groups[r,c]
        got=[tuple(map(int,v.split(','))) for v in next(results).split()]
        assert len(got)==9 and tuple(v[0] for v in got) in options,(r,c,got)
        for k,(_,lo,hi) in enumerate(got):
            assert set(range(lo,hi+1))=={w[k] for w in options},(r,c,k,lo,hi)
            cells+=1
        assert (len(options)==1)==(max(r)==s or max(c)==s)
        cases+=1
        unique+=len(options)==1
assert next(results,None) is None
print('matrices',plans,'margins',cases,'cells',cells,'unique',unique)
PY
