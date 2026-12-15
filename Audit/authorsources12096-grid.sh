#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAuthorSourcesComplete
open Obligations.Audit BookSourceOrders BookSharedSources BookPriority
open BookFill BookFill.ChargeTests
open BookAuthorSources BookCoercion BookDiagnosis.Positive
def main : IO Unit := do
  for mode in [Reading.author,.hypotheticalOrder] do
    let j := job mode
    for day in [0:18] do
      IO.println (BookElection.accrued j.file j.hearing j.record day)
    for v in [Variant.registered,.waiting,.minimum] do
      for x in [none,some 11,some 12,some 16,some 17,some 39,some 40] do
        for gap in [none,some (-1),some 0,some 15,some 30,some 31] do
          for rs in [[],repeatAt 0,repeatAt 1,[unknown,evidence .applicable],
              [evidence .applicable,evidence .absent],[unknown,entry opposite 0 true]] do
            for m in [Mode.before,.after] do
              for court in [0,1,8,9] do
                IO.println (testCourt mode v x gap rs m court)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
counts=[0,0]
total=0
for mode in range(2):
    for day in range(18):
        assert int(next(rows))==mode*3*max(0,min(12,day)-9), (mode,day)
    for v,x,g,r,after,c in product(range(3),[None,11,12,16,17,39,40],
                                   [None,-1,0,15,30,31],range(6),range(2),[0,1,8,9]):
        offset=[x==16,x is not None and 12<=x<=39,x is None][v]
        possible=r in (0,3) or (r==1 and after==1)
        good=offset and (g is None or 0<=g<=30) and possible and c==9*mode
        got=next(rows).strip()
        assert got==str(good).lower(),(mode,v,x,g,r,after,c,got)
        counts[mode]+=good
        total+=1
assert next(rows,None) is None and total==12096 and counts==[120,120]
print("authorsources12096",*counts,total-sum(counts),36)
PY
