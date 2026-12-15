#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReadingCaseTests
open Obligations.Audit Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  let examples : List (List Point) := [[],[⟨410,25⟩],[⟨420,30⟩],[⟨400,0⟩],
    [⟨410,25⟩,⟨420,30⟩],[⟨410,25⟩,⟨410,26⟩],[⟨421,30⟩]]
  for r in [BookCoercion.Reading.author,.hypotheticalOrder] do
    for money in [0,9,1] do
      for xs in examples do
        for i in [:107] do
          let ys := if i < 51 then [Point.mk 420 i] else [⟨415,i-51⟩,⟨420,30⟩]
          IO.println (BookReadingCase.run r money xs ys)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

count=0
def exists(xs,ys):
    if any(x>420 for x,y in xs):return False
    if xs!=sorted(xs):return False
    pairs=sorted(xs+ys+[(0,0),(450,50)])
    return all(0<=b-a<=y-x for (x,a),(y,b) in zip(pairs,pairs[1:]))
examples=[[],[(410,25)],[(420,30)],[(400,0)],[(410,25),(420,30)],[(410,25),(410,26)],[(421,30)]]
for amount,money,xs,i in product([0,9],[0,9,1],examples,range(107)):
    ys=[(420,i)] if i<51 else [(415,i-51),(420,30)]
    expected=money==amount and exists(xs,ys)
    assert json.loads(next(results))==expected,(amount,money,xs,ys)
    count+=1
assert next(results,None) is None
print("reading105",count)
PY
