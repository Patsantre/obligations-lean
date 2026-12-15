#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSetoffNoticeCase
open Obligations Obligations.Audit.BookSetoffNotice
def dates : List Surety.Moment := [day 9, day 10, ⟨10,1⟩, day 11]
def main : IO Unit := do
  for t in dates do
    for b in dates do
      for o in dates do
        for share in [25,75,100] do
          for cap in [0,20,55,80] do
            for k in [true,false] do
              for r in [none,some AssignedSetoff.Reading.sarbash2016,some .inclusive322,some .plenum54] do
                match sample t b o share cap k r with
                | .ok (some (a,c,x)) => IO.println s!"{a} {c} {x}"
                | .error (.notice .delivery) => IO.println "gap"
                | .error (.history .chronology) => IO.println "order"
                | _ => IO.println "unexpected"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=gaps=orders=changes=0
for t,b,o,share,cap,known in product(range(4),range(4),range(4),[25,75,100],[0,20,55,80],[True,False]):
    row=[]
    for r in range(4):
        if cap and o<b:
            answer='order'
            orders+=1
        elif cap and not known:
            answer='gap'
            gaps+=1
        else:
            valid=(b<t if r<2 else b<=t) and (r==3 or o<=t)
            amount=min(60,cap,share) if valid else 0
            answer=f'{100-share} {share-amount} {amount}'
        actual=next(results).strip()
        assert actual==answer,(t,b,o,share,cap,known,r,answer,actual)
        row.append(actual)
        count+=1
    assert row[0]==row[1]
    changes+=row[0]!=row[2]
assert next(results,None) is None
print("notice606",count,"gap",gaps,"chronology",orders,"differences",changes)
PY
