#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReconcileIntegration
open Obligations.Audit.BookReconcile Obligations.Audit.BookCascade Obligations.Audit.BookQuota
def render (t : Trace) := String.intercalate "," (t.map fun x => s!"{x "часть"},{x "B"},{x "C"}")
def label : Option Verdict → String
  | none => "invalid"
  | some .unique => "unique"
  | some .ambiguous => "ambiguous"
  | some .conflict => "conflict"
def main : IO Unit := do
  let demo : File := ⟨names, steps 1 0, inputs 1 1 1⟩
  for f in [{demo with names := ["B","B"]},{demo with names := ["часть","B"]},
            {demo with steps := [event 2 0 false,event 1 0 false]},
            {demo with steps := [{event 2 0 false with groups := [["B"],["B"]]}]}] do
    IO.println (label (review f []))
  for a in [1,2,3] do
    for b in [1,2,3] do
      for c in [0,1,2,3] do
        for n in [1,2,3,4,9] do
          for i in [0,1,2,3,4,5] do
            let f : File := ⟨names, steps n i, inputs a b c⟩
            for ds in [[],[Note.balance "B" 0],[Note.payment "W1" "часть" 1],
                [Note.payment "W2" "C" 1,Note.balance "часть" 0],
                [Note.payment "W1" "B" 1,Note.payment "W1" "B" 0]] do
              IO.println (String.intercalate " " (label (review f ds) :: (solve f ds).map render))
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
assert [next(results).strip() for _ in range(4)]==['invalid']*4
for a,b,c,n,i in product(range(1,4),range(1,4),range(4),[1,2,3,4,9],range(6)):
 start=(a,b,c)
 traces=set()
 for first in options(start,2,i,1):
  rem=tuple(x-y for x,y in zip(start,first))
  for second in options(rem,n,i,2):
   traces.add(first+second)
 for test in [lambda t: True,lambda t: b==t[1]+t[4],lambda t: t[0]==1,
              lambda t: t[5]==1 and a==t[0]+t[3],lambda t: False]:
  want={t for t in traces if test(t)}
  status,*rows=next(results).split()
  got={tuple(map(int,r.split(','))) for r in rows}
  assert got==want and len(got)==len(rows),(start,n,i,got,want)
  assert status==('conflict' if not want else 'unique' if len(want)==1 else 'ambiguous')
  counts[status]+=1
assert sum(counts.values())==5400 and next(results,None) is None
print('reconcile5400',sum(counts.values()),dict(counts),'invalid',4)
PY
