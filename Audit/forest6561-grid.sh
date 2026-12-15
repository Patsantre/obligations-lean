#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookForestBoundary
open Obligations.Audit.BookForest
def tri : List Nat := [0,1,2]
def bits : List Nat := [0,1]
def child (i : Nat) := if i < 4 then [i+1] else []
def agree (_ j : Nat) (x y : Nat → Nat) := x j == y j
def tableOf (menus links : List Nat) (i : Nat) : List (Nat → Nat) :=
  if i == 4 then [fun _ => 0] else
  let m := menus.getD i 2
  let r := links.getD i 2
  (bits.filter fun x => m == 2 || m == x).bind fun x =>
    (bits.filter fun y => r == 2 || (x+y)%2 == r).map fun y =>
      fun k => if k == i then x else y
def main : IO Unit := do
  for a in tri do
   for b in tri do
    for c in tri do
     for d in tri do
      for e in tri do
       for f in tri do
        for g in tri do
         for h in tri do
          let data := tableOf [a,b,c,d] [e,f,g,h]
          let test := accepted (V := fun _ : Nat => Nat) data child agree [0]
          IO.println s!"{test 0} {test 1} {test 2} {test 3} {test 4}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys

lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==6561
scores=[0]*5
for case,line in zip(product(range(3),repeat=8),lines):
    m,r=case[:4],case[4:]
    last=-1
    for x in product(range(2),repeat=5):
        depth=-1
        for i in range(4):
            if m[i] not in [2,x[i]] or r[i] not in [2,x[i]^x[i+1]]: break
            depth=i
        if depth==3 and x[4]==0: depth=4
        last=max(last,depth)
    want=[i<=last for i in range(5)]
    assert line==' '.join(str(y).lower() for y in want),(case,line,want)
    for i,y in enumerate(want): scores[i]+=y
assert scores[3]>scores[4]>0
print("forest6561",len(lines),"passed_by_depth",*scores,"last_step_conflicts",scores[3]-scores[4])
PY
