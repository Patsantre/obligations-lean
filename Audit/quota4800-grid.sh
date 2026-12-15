#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookQuotaIntegration
open Obligations.Audit.BookQuota Obligations.Audit.BookCascade Obligations.Audit.BookRefine
def showTrace (t : Trace) := String.intercalate " " (t.map fun x => s!"{x "часть"} {x "B"} {x "C"}")
def main : IO Unit := do
  for a in [0,1,2,3,4] do
    for b in [0,1,2,3,4] do
      for c in [0,1,2,3] do
        for n in [0,1,2,3,4,5,6,10] do
          for i in [0,1,2,3,4,5] do
            let start := inputs a b c
            let ss := steps n i
            IO.println s!"{factor ss start} {showTrace (ledger false ss start)} {showTrace (ledger true ss start)}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from fractions import Fraction
from math import floor,ceil
from collections import Counter
counts=Counter()
def options(amounts,paid,mode,step):
 groups=[[(0,1,2)],[(0,1),(2,)],[(1,),(0,2)],[(2,)],[(0,)] if step==1 else [(0,1,2)],[(1,2),(0,)]][mode]
 choices={(0,0,0)}
 for group in groups:
  d=sum(amounts[j] for j in group)
  if not d: continue
  use=min(paid,d)
  quotas=[Fraction(use*amounts[j],d) for j in group]
  feasible=set()
  for vals in product(*[{floor(q),ceil(q)} for q in quotas]):
   if sum(vals)!=use:continue
   for old in choices:
    row=list(old)
    for j,v in zip(group,vals):row[j]=v
    feasible.add(tuple(row))
  choices=feasible
  paid-=use
 return choices
for a,b,c,n,i in product(range(5),range(5),range(4),[0,1,2,3,4,5,6,10],range(6)):
 row=tuple(map(int,next(results).split()))
 k,lo,hi=row[0],row[1:7],row[7:]
 start=(a,b,c)
 traces=set()
 for first in options(start,2,i,1):
  rem=tuple(x-y for x,y in zip(start,first))
  for second in options(rem,n,i,2):
   traces.add(first+second)
 assert lo in traces and hi in traces and k>0,(row,traces)
 assert (lo==hi)==(k==1)==(len(traces)==1)
 ends={tuple(x+y for x,y in zip(t,t[3:])) for t in traces}
 counts['unique' if len(traces)==1 else 'same_end' if len(ends)==1 else 'different_ends']+=1
assert sum(counts.values())==4800 and next(results,None) is None
print('quota4800',sum(counts.values()),dict(counts))
PY
