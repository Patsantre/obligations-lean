#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCoupledIntegration
open Obligations.Audit.BookCoupled
def allowed (a b c p q i : Nat) : List Nat :=
  [0,1].filter fun n =>
    let t := if i = 0 then a else if i = 1 then b else c
    (t = 2 || n = t) && (i = 2 || p != 2 || n = 0) && (i = 0 || q != 2 || n = 1)
def linkedBy (a b c p q i j : Nat) : Bool :=
  let tag := fun x => if x = 0 then a else if x = 1 then b else c
  tag i = tag j || (p != 0 && i != 2 && j != 2) || (q != 0 && i != 0 && j != 0)
def main : IO Unit := do
  let ids := [0,1,2]
  for a in ids do
    for b in ids do
      for c in ids do
        for x in ids do
          for y in ids do
            for z in ids do
              for p in ids do
                for q in ids do
                  let d := allowed a b c p q
                  IO.println s!"{scan (linkedBy x y z p q) d ids} {scan (linkedBy x y z 0 0) d ids} {scan (linkedBy x y z 1 1) d ids}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from collections import Counter
counts=Counter()
def replies(kind,last):
 if kind==0:return [None,0,1]
 if kind==1:return [0,1]
 return [last]
for a,b,c,x,y,z,p,q in product(range(3),repeat=8):
 values=next(results).split()
 assert len(values)==3 and all(v in ('true','false') for v in values)
 full,weak,strong=(v=='true' for v in values)
 ways=set()
 for tags in product(range(2),repeat=3):
  n=(tags[x],tags[y],tags[z])
  if not all(t==2 or t==m for t,m in zip((a,b,c),n)):continue
  for s,t in product(replies(p,0),replies(q,1)):
   if s is not None and not n[0]==s==n[1]:continue
   if t is not None and not n[1]==t==n[2]:continue
   ways.add(n)
 assert full==bool(ways) and (not full or weak) and (not strong or full),(a,b,c,x,y,z,p,q,values,ways)
 counts['pass' if full else 'fail']+=1
 if weak and not full:counts['false_pass']+=1
 if full and not strong:counts['false_fail']+=1
assert counts['pass']+counts['fail']==6561 and next(results,None) is None
assert counts['false_pass'] and counts['false_fail']
print('coupled6561',6561,dict(counts))
PY
