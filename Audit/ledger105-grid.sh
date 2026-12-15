#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLedgerTests
open Obligations.Audit Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  let cases₀ : List (List Point) := [[],[⟨410,25⟩],[⟨420,30⟩],[⟨400,0⟩],
    [⟨410,25⟩,⟨420,30⟩],[⟨410,25⟩,⟨410,26⟩],[⟨421,30⟩],[⟨410,25⟩,⟨409,25⟩]]
  for r in [BookCoercion.Reading.author,.hypotheticalOrder] do
    for court in [0,9,1] do
      for xs in cases₀ do
        for ys in [[],[⟨451,50⟩],[⟨420,30⟩,⟨420,31⟩],[⟨450,50⟩],[⟨0,0⟩]] do
          IO.println (BookLedger.options r court xs ys)
        for i in [:51] do
          IO.println (BookLedger.options r court xs [⟨420,i⟩])
        for i in [24:37] do
          for j in [24:37] do
            IO.println (BookLedger.options r court xs [⟨415,i⟩,⟨425,j⟩])
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

count=0
histories=[[],[(410,25)],[(420,30)],[(400,0)],[(410,25),(420,30)],[(410,25),(410,26)],[(421,30)],[(410,25),(409,25)]]
queries=[[],[(451,50)],[(420,30),(420,31)],[(450,50)],[(0,0)]]
queries += [[(420,i)] for i in range(51)]
queries += [[(415,i),(425,j)] for i,j in product(range(24,37),repeat=2)]
def allowed(xs,ys):
    if any(n>420 for n,_ in xs) or xs!=sorted(xs) or any(n>450 for n,_ in ys):return []
    possible=[(1<<51)-1]*451
    possible[0]=1
    possible[-1]=1<<50
    for n,b in xs+ys:possible[n]&=1<<b
    for n in range(1,451):
        prev=possible[n-1]
        possible[n]&=prev|(prev<<1)
    for n in range(449,419,-1):
        after=possible[n+1]
        possible[n]&=after|(after>>1)
    return [50-k for k in range(51) if possible[420]&(1<<k)]
for amount,court,xs,ys in product([0,9],[0,9,1],histories,queries):
    expected=allowed(xs,ys) if amount==court else []
    actual=json.loads(next(results))
    assert actual==expected,(amount,court,xs,ys,actual,expected)
    count+=1
assert next(results,None) is None
print("ledger105",count)
PY
