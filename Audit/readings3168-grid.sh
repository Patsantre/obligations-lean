#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAuthorArchiveRun
open Obligations.Audit Obligations.Audit.BookAuthorArchive Obligations.Audit.BookFill.ChargeTests
def examples (date : Bool) : List Queries :=
  let filed := {later with atTime := endDate}
  let ignored := {later with route := .informalDemand}
  [[],[([],1)],[([later],cap date)],[([later],cap date + 1)],
   [([filed],1),([filed,ignored],2)],[([],0),([later],cap date),([filed],100)]]

def main : IO Unit := do
  for date in [false,true] do
    for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
      for k in List.range 33 do
        for court in [0,1,8,9] do
          for qs in examples date do
            IO.println (BookAuthorArchive.run mode date ((k : Int) - 1) court qs)

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
counts=[0]*4
for date,mode,delta,court,i in product(range(2),range(2),range(-1,32),[0,1,8,9],range(6)):
    limit=min(500,1000-[300,700][date])
    queries=[[],[('empty',1)],[('early',limit)],[('early',limit+1)],
             [('same',1),('same',2)],[('empty',0),('early',limit),('same',100)]][i]
    possible=any(all({'empty':0,'early':limit,'same':v}[tag]==n for tag,n in queries)
                 for v in range(limit+1))
    expected=0<=delta<=30 and court==(3*3 if mode else 0) and possible
    got=next(results).strip()
    assert got==str(expected).lower(),(date,mode,delta,court,i,got)
    counts[2*date+mode]+=expected
assert next(results,None) is None and counts==[93]*4
print('readings3168 3168',*counts)
PY
