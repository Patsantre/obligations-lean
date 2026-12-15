#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRefineIntegration
open Obligations.Audit.BookRefine
open Obligations Obligations.Audit.BookCascade Obligations.Audit.BookUndue
def main : IO Unit := do
  for a in [1,2,3,4] do
    for b in [1,2,3,4,5] do
      for c in [1,2,3] do
        for n in [1,2,3,4,5,6,7,8,9,10] do
          for i in [0,1,2,3,4,5] do
            let start := inputs a b c
            let ss := steps n i
            let k := factor ss start
            match runAt k ss start with
            | .error _ => IO.println "error"
            | .ok z => IO.println s!"{k} {z "часть"} {z "B"} {z "C"}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from collections import Counter
from fractions import Fraction
counts=Counter()
for a,b,c,n,mode in product(range(1,5),range(1,6),range(1,4),range(1,11),range(6)):
 got=next(results).strip()
 amounts=list(map(Fraction,[a,b,c]))
 k=int(got.split()[0])
 assert k>0
 exact=True
 for step,paid in enumerate([2,n],1):
  groups=[[(0,1,2)],[(0,1),(2,)],[(1,),(0,2)],[(2,)],[(0,)] if step==1 else [(0,1,2)],[(1,2),(0,)]][mode]
  for group in groups:
   den=sum(amounts[j] for j in group)
   if not den:continue
   use=min(paid,den)
   slices=[Fraction(use*amounts[j],den) for j in group]
   for j,x in zip(group,slices):
    assert (x*k).denominator==1
    exact &= x.denominator==1
    amounts[j]-=x
   paid-=use
 expected=" ".join(map(str,[k]+[k*x for x in amounts]))
 assert got==expected,(a,b,c,n,mode,got,expected)
 assert (k==1)==exact
 counts["original" if exact else "refined"]+=1
assert sum(counts.values())==3600 and next(results,None) is None
print("refine3600",sum(counts.values()),dict(counts))
PY
