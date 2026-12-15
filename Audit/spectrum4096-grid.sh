#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSpectrumIntegration
open Obligations.Audit.BookSpectrum Obligations.Audit.BookCoupled Obligations.Audit.ParagraphFields
abbrev Entry := Report Nat (fun _ => Nat)
def link (i j mask : Nat) : List Entry :=
  ((List.range 4).filter (fun k => mask.testBit k)).map fun k t =>
    if t = i then some (k / 2) else if t = j then some (k % 2) else none

def project (rows : List (List Entry)) : Nat :=
  let ps := Obligations.Audit.BookProjection.patterns [0,1,2] rows
  ((List.range 4).filter (fun k => ps.any fun f =>
    f 0 == some (k/2) && f 1 == some (k%2))).foldl (fun m i => m + 2^i) 0
def main : IO Unit := do
  for a in List.range 16 do
    for b in List.range 16 do
      for c in List.range 16 do
        let x := link 0 1 a
        let y := link 1 2 b
        let z := link 2 0 c
        let t := fun i n => (256*a+16*b+c).testBit (3*i+n)
        let js := thin t [0,1,2,3] (upto 2)
        let hits := amounts 2 t js
        let vals := hits.foldl (fun m i => m + 2^i) 0
        IO.println s!"{project [x,y,z]} {project [x,y]} {project [x,z]} {project [y,z]} {vals} {js.length} {check 2 t [(0,js)]}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from collections import Counter
counts=Counter()
def holds(mask,x,y):return bool(mask & (1<<(2*x+y)))
for a,b,c in product(range(16),repeat=3):
 fields=next(results).split()
 p,q,r,s,vals,size=map(int,fields[:6])
 def mask(i,j,k):
  return sum(1<<(2*x+y) for x,y in product(range(2),repeat=2)
             if any(holds(i,x,y) and holds(j,y,z) and holds(k,z,x) for z in range(2)))
 expect=(mask(a,b,c),mask(a,b,15),mask(a,15,c),mask(15,b,c))
 assert (p,q,r,s)==expect,(a,b,c,p,q,r,s,expect)
 counts['can_drop' if p in (q,r,s) else 'all_needed']+=1
 if p and any(m!=p for m in (q,r,s)):counts['lost_precision']+=1
 code=256*a+16*b+c
 want=7
 for j in range(4):want&=(code>>(3*j))&7
 assert len(fields)==7 and vals==want and size<=3 and fields[6]==str(bool(want)).lower()
 counts['feasible' if want else 'empty']+=1
 if want==5:counts['hole']+=1
assert counts['feasible']+counts['empty']==4096 and next(results,None) is None
assert counts['hole'] and counts['lost_precision']
print('spectrum4096',4096,dict(counts))
PY
