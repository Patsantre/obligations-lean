#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRefundIntegration
open Obligations Obligations.Audit.BookRefund
def pair : List Case → String
  | [a,b] => s!"{a.remaining}/{b.remaining}"
  | _ => "wrong"
def main : IO Unit := do
  for a in [1,2,3,4,5,6] do
    for b in [1,2,3,4,5,6] do
      for n in [1,2,3,4,5,6,7,8,9,10] do
        for mode in [0,1,2,3,4,5] do
          IO.println (String.intercalate " " ((plans a b n mode).map pair))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=empty=unique=many=full=0
for a,b,n,mode in product(range(1,7),range(1,7),range(1,11),range(6)):
 got=next(results).split()
 expected=set()
 if mode!=5:
  for remainderA,remainderB in product(range(a+1),range(b+1)):
   usedA=a-remainderA
   usedB=b-remainderB
   if usedA+usedB>n:continue
   if usedA and mode not in (0,1):continue
   if usedB and mode not in (0,2):continue
   expected.add(f'{remainderA}/{remainderB}')
   full+=usedA+usedB==n
 assert sorted(got)==sorted(expected),(a,b,n,mode,got,expected)
 count+=1
 empty+=not got
 unique+=len(got)==1
 many+=len(got)>1
assert count==2160 and next(results,None) is None
print("refund2160",count,"empty",empty,"unique",unique,"many",many,"fully allocated pairs",full)
PY
