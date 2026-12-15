#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCascadeIntegration
open Obligations Obligations.Audit.BookCascade Obligations.Audit.BookUndue
def main : IO Unit := do
  for a in [1,2,3,4] do
    for b in [1,2,3,4,5] do
      for c in [1,2,3] do
        for n in [1,2,3,4,5,6,7,8,9,10] do
          for i in [0,1,2,3,4,5] do
            let start := inputs a b c
            let ss := steps n i
            match result ss start with
            | .error (w,f) => IO.println s!"{w} {f.id} {f.numerator} {f.denominator}"
            | .ok z =>
              let checked := verify (stamp 13) (stamp 13) (sources start) (reports ss start z) ss (policy i)
              IO.println s!"{checked} {z "часть"} {z "B"} {z "C"}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from collections import Counter
from fractions import Fraction
counts=Counter()
for a,b,c,n,mode in product(range(1,5),range(1,6),range(1,4),range(1,11),range(6)):
 got=next(results).strip()
 amounts=[a,b,c]
 fault=None
 for step,paid in enumerate([2,n],1):
  groups=[[(0,1,2)],[(0,1),(2,)],[(1,),(0,2)],[(2,)],[(0,)] if step==1 else [(0,1,2)],[(1,2),(0,)]][mode]
  for group in groups:
   den=sum(amounts[j] for j in group)
   if not den:continue
   use=min(paid,den)
   slices=[Fraction(use*amounts[j],den) for j in group]
   for j,x in zip(group,slices):
    if x.denominator!=1:
     fault=f"W{step} {['часть','B','C'][j]} {use*amounts[j]} {den}"
     break
    amounts[j]-=int(x)
   if fault:break
   paid-=use
  if fault:break
 expected=fault or "true "+" ".join(map(str,amounts))
 assert got==expected,(a,b,c,n,mode,got,expected)
 counts[got.split()[0]]+=1
assert sum(counts.values())==3600 and next(results,None) is None
print("tiers3600",sum(counts.values()),dict(counts))
PY
