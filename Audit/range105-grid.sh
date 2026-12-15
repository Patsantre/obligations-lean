#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSharedRangePlan
open Obligations.Audit.BookSharedRange
open Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  let tests : List (List (List Point)) := [[],[[]],[[⟨1,0⟩]],[[⟨1,0⟩],[⟨2,2⟩]],
    [[⟨2,1⟩],[⟨1,1⟩]],[[⟨1,1⟩,⟨2,1⟩],[⟨1,1⟩]],[[⟨2,1⟩,⟨1,1⟩]],
    [[⟨1,1⟩],[⟨1,0⟩]],[[⟨2,2⟩],[⟨3,3⟩],[⟨4,3⟩]]]
  for p in [:7] do
    for l in [:8] do
      for n in [:8] do
        for c in [0,3,7] do
          for fix in [none,some 0,some 1,some 2,some 4,some 7] do
            for rows in tests do
              match summary ⟨p,l,n,c,fix⟩ rows with
                | none => IO.println "[]"
                | some (a,b) => IO.println [a,b]
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
tests=[[],[[]],[[(1,0)]],[[(1,0)],[(2,2)]],[[(2,1)],[(1,1)]],[[(1,1),(2,1)],[(1,1)]],[[(2,1),(1,1)]],[[(1,1)],[(1,0)]],[[(2,2)],[(3,3)],[(4,3)]]]
from itertools import accumulate
paths={}
for p in range(7):
    for steps in product([0,1],repeat=p):
        paths.setdefault((p,sum(steps)),[]).append(list(accumulate(steps,initial=0)))
count=good=0
for p,l,n,c,f,rows in product(range(7),range(8),range(8),[0,3,7],[None,0,1,2,4,7],tests):
    feasible=set()
    if n<=p and all(sorted(xs)==xs for xs in rows):
        for v in paths.get((p,l),[]):
            if (f is None or v[n]==f) and all(x<=n and v[x]==y for xs in rows for x,y in xs):
                feasible.add(l-v[n]-c)
    answer=json.loads(next(results))
    expected=[min(feasible),max(feasible)] if feasible else []
    assert answer==expected and (not feasible or len(feasible)==expected[1]-expected[0]+1),(p,l,n,c,f,rows,expected,answer)
    count+=1
    good+=bool(feasible)
assert not list(results)
print('range105',count,good)
PY
