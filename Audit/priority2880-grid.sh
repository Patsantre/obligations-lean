#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRefundOrderIntegration
open Obligations Obligations.Audit.BookRefundOrder Obligations.Audit.BookRefund
def reprPair : List Case → String
  | [a,b] => s!"{a.remaining}/{b.remaining}"
  | _ => "wrong"
def main : IO Unit := do
  for a in [1,2,3,4,5,6] do
    for b in [1,2,3,4,5,6] do
      for n in [1,2,3,4,5,6,7,8,9,10] do
        for i in [0,1,2,3,4,5,6,7] do
          let verdict := match compute [step n i] ⟨a,b⟩ with
            | .ok r => s!"{r.first}/{r.second}"
            | .error (_, .scope (.chosen .enrichment)) => "special"
            | .error (_, .choice .receipt) => "unknown"
            | .error (_, .amount .fractionalUnit) => "fraction"
            | _ => "wrong"
          IO.println (String.intercalate " " (verdict :: (answers a b n i).map reprPair))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from collections import Counter
counts=Counter()
for a,b,n,i in product(range(1,7),range(1,7),range(1,11),range(8)):
 got=next(results).split()
 opts=[]
 if i<6:
  for x,y in product(range(a+1),range(b+1)):
   if x+y>n:continue
   if i==3:
    if y or (x<a and x<n):continue
   elif i==4:
    if x or (y<b and y<n):continue
   else:
    if x+y<n and (x<a or y<b):continue
    if i in (0,5) and x*b!=y*a:continue
    if i==1 and y and x<a:continue
    if i==2 and x and y<b:continue
   opts.append(f"{a-x}/{b-y}")
 assert len(opts)<=1
 label="special" if i==7 else "unknown" if i==6 else "fraction" if not opts else "unique"
 expected=[label] if not opts else opts+opts
 assert got==expected,(a,b,n,i,got,expected)
 counts[label]+=1
assert sum(counts.values())==2880 and next(results,None) is None
print("priority2880",sum(counts.values()),dict(counts))
PY
