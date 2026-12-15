#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCurveTests
open Obligations.Audit.BookCurve Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  let samples : List (List Point) := [[],[⟨410,25⟩],[⟨410,25⟩,⟨420,30⟩],
    [⟨1,1⟩,⟨1,1⟩,⟨50,50⟩],[⟨400,0⟩],[⟨410,25⟩,⟨409,25⟩],[⟨421,30⟩],[⟨410,25⟩,⟨410,26⟩]]
  for xs in samples do
    for n in [:453] do
      match query xs n with
      | .error .amount => IO.println (-2 : Int)
      | .error .history => IO.println (-1 : Int)
      | .ok (l,u) => IO.println (100*l+u)
  for n in [410:422] do
    for i in [24:37] do
      for j in [24:37] do
        IO.println (together [⟨410,25⟩] [⟨n,i⟩,⟨420,j⟩])
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

def paths(xs):
    constraints=[{0}]+[set(range(51)) for _ in range(449)]+[{50}]
    for n,i in xs:
        constraints[n] &= {i}
    for k in range(1,451):
        prev=constraints[k-1]
        constraints[k] &= prev | {i+1 for i in prev}
    for k in range(449,-1,-1):
        after=constraints[k+1]
        constraints[k] &= after | {i-1 for i in after}
    return constraints
count=0
for xs in [[],[(410,25)],[(410,25),(420,30)],[(1,1),(1,1),(50,50)],[(400,0)],[(410,25),(409,25)],[(421,30)],[(410,25),(410,26)]]:
    states=paths(xs)
    good=bool(states[0]) and xs==sorted(xs) and all(n<=420 for n,_ in xs)
    for n in range(453):
        expect=-1 if not good else -2 if n>450 else 100*min(states[n])+max(states[n])
        assert int(next(results))==expect,(xs,n,expect)
        count+=1
for n,i,j in product(range(410,422),range(24,37),range(24,37)):
    states=paths([(410,25),(n,i),(420,j)])
    assert json.loads(next(results))==bool(states[0]),(n,i,j)
    count+=1
assert next(results,None) is None
print("curve105",count)
PY
