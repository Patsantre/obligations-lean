#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookImputeTests
open Obligations PaymentAllocation Audit.BookImpute
def main : IO Unit := do
  for i in [:6] do
    for j in [:6] do
      for k in [:6] do
        let key := fun n : Nat => Key.mk (decide (3 ≤ n)) (n%3)
        let xs : Input := [(key i,⟨1,2⟩),(key j,⟨2,3⟩),(key k,⟨3,5⟩),(key j,⟨4,0⟩)]
        for paid in [:13] do
          match execute (amounts xs) paid with
          | none => IO.println "?"
          | some rs => IO.println (String.intercalate ";" (rs.map fun g =>
              String.intercalate "," (g.map toString)))
  for x in [:7] do
    for y in [:7] do
      for t in [:7] do
        for a in [false,true] do
          for b in [false,true] do
            let o := (PairTiming.dated x y).defaultOrder (strength a) (strength b) t
            let p := (choose (binary x y a b)).toOption
            IO.println (if p = some o then "0" else "1")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,groupby
from fractions import Fraction
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
cases=gaps=pairs=diff=0
for i,j,k,paid in product(range(6),range(6),range(6),range(13)):
    rows=sorted(zip([i,j,k,j],[2,3,5,0]),key=lambda row:row[0])
    left=paid
    out=[]
    for _,g in groupby(rows,lambda row:row[0]):
        amounts=[x[1] for x in g]
        due=sum(amounts)
        used=min(left,due)
        portions=[Fraction(used*n,due) if due else Fraction(0) for n in amounts]
        if any(q.denominator!=1 for q in portions):
            gaps+=1
            out=['?']
            break
        out.append(','.join(map(str,portions)))
        left-=used
    expected=';'.join(out)
    got=next(results)
    assert got==expected,(i,j,k,paid,got,expected)
    cases+=1
for x,y,t,a,b in product(range(7),range(7),range(7),range(2),range(2)):
    expected=int((x<=t<y and a and not b) or (y<=t<x and b and not a))
    got=int(next(results))
    assert got==expected,(x,y,t,a,b,expected,got)
    pairs+=1
    diff+=got
assert next(results,None) is None
print('lists',cases,'fractional',gaps,'pairs',pairs,'different',diff)
PY
