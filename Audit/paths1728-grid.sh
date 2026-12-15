#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPaths
open Obligations.Audit.BookPaths
open Obligations.Audit.BookEditionsTests
open Obligations.Audit.BookAfterCut (early payments9)
open Obligations.Audit.BookSameData (minorFile)
def main : IO Unit := do
  let mut items : List (Item minorFile payments9) := []
  for docs in [[doc 3 300 []],[doc 3 500 []],dispute 300 500,dispute 200 300] do
    for b in [(0,500),(200,200),(300,300)] do
      items := items ++ [⟨early,docs,b.1,b.2⟩]
  for x in items do
    for y in items do
      for z in items do
        let a : Slot → Item minorFile payments9 := fun i =>
          match i with | .left => x | .middle => y | .right => z
        let ks := [Slot.left,.middle,.right]
        IO.println s!"{test a .common ks} {test a .ordered ks}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,combinations
import sys
rows=open(sys.argv[1]).read().splitlines()
items=list(product([(300,),(500,),(300,500),(200,300)],[(0,500),(200,200),(300,300)]))
def choices(item):
    amounts,(low,high)=item
    return range(max(low,max(amounts)-300),min(high,min(amounts))+1,100)
def possible(group,ordered):
    # All endpoints are multiples of 100. Rounding down preserves order and equality.
    for answers in product(*map(choices,group)):
        keys=[(v,n) for (vals,_),n in zip(group,answers) for v in vals]
        if all(x<=y for i,x in keys for j,y in keys if (i<=j if ordered else i==j)):
            return True
    return False
assert len(rows)==len(items)**3
counts=[0,0]
missed=0
for row,triple in zip(rows,product(items,repeat=3)):
    ok=[possible(triple,r) for r in (False,True)]
    assert row==' '.join(str(x).lower() for x in ok),(row,triple,ok)
    counts=[x+int(b) for x,b in zip(counts,ok)]
    missed+=int(not ok[0] and all(possible(pair,False) for pair in combinations(triple,2)))
assert missed>0
print('paths1728',len(rows),'common',counts[0],'ordered',counts[1],'missed_by_pairs',missed)
PY
