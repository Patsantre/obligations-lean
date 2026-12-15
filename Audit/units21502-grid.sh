#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimMixedUnits
open Obligations.Audit BookClaimMixedRun BookClaimMixed BookClaimChannels
open BookClaimCessionTests (buyer msg)
open BookClaimJournal (sums)
open BookClaimScale (magnify)
def checkAt (p z y k : Nat) : IO Unit := do
  let rs := [BookClaimMixedTests.r,⟨BookPointLinks.sample 2 y 12 12,BookClaimSeriesTests.equal⟩]
  match solve buyer msg ⟨k*290,k*100⟩ (k*p) (rs.map (magnify k)) (k*z) with
  | .error .allocation => IO.println "Z"
  | .error (.later ⟨0,.amount .fractionalUnit⟩) => IO.println "F"
  | .error _ => throw (IO.userError "unexpected error")
  | .ok m =>
    let t := finish (cut ⟨k*290,k*100⟩ (k*p) (k*z) m.xs) m.us m.ys
    IO.println s!"S {t.held.first} {t.held.second} {t.acquired} {(sums m.ys).spare}"
def main : IO Unit := do
  for p in [1,39,100,145,260,280,289] do
    for z in [:30] do
      for y in [1,2,29,90,351] do
        for k in [1,2,3,5,7,10,13,26,39,90,100,160,161,162,250,251,252,351,502,1000] do
          checkAt p z y k
  for k in [1:503] do
    checkAt 100 0 1 k
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from fractions import Fraction
from itertools import product,chain
from pathlib import Path
from collections import Counter
import sys
data=iter(Path(sys.argv[1]).read_text().splitlines())
def expected(p,z,y,k):
    a,b,c=261-p+z,90,p-z
    if min(a,c)<0:return 'Z'
    used=min(y,a+b)
    first=Fraction(a*used,a+b)
    if k%first.denominator:return 'F'
    vals=[a-first,b-used+first,c,y-used]
    assert sum(vals[:3])+39+y-vals[3]==390
    return "S "+" ".join(str(v*k) for v in vals)
grid=product([1,39,100,145,260,280,289],range(30),[1,2,29,90,351],
             [1,2,3,5,7,10,13,26,39,90,100,160,161,162,250,251,252,351,502,1000])
counts=Counter()
good=[]
for row in chain(grid,((100,0,1,k) for k in range(1,503))):
    actual=next(data)
    assert actual==expected(*row),(row,actual,expected(*row))
    if row[:3]==(100,0,1) and actual.startswith('S'):good.append(row[3])
    counts[actual[0]]+=1
assert next(data,None) is None and good==[251,502,251,502]
print('units21502',sum(counts.values()),*(f'{k}={counts[k]}' for k in 'SZF'),'first=251')
PY
