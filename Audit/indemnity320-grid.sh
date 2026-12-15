#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookIndemnityExact
open Obligations Obligations.Audit BookIndemnity
open BookSync (history freeze key file)
def output (a : Accounts) (xs : Book) : IO Unit := do
  if BookIndemnity.check a xs then
    let f := allocate a xs
    let s := report a xs "цена" f
    IO.println s!"{s.received} {s.eligible} {s.credited} {s.outside} {s.left} {f "A"} {f "B"}"
  else IO.println "no"
def main : IO Unit := do
  for d in [14,15,20,25,26] do
    for prior in [0,50,290,291] do
      for x in [none,some 0,some 140,some 290] do
        for y in [none,some 100,some 150,some 290] do
          let ok := verify (BookCaseKey.second 15) (freeze false) key file history d
            (receipts x y) (ledger prior) [()]
          IO.println ok
  for prior in [0,50,290,291] do
    for m in [0,80,290,450,451] do
      for x in [none,some 0,some 30,some 140,some 290] do
        for y in [none,some 0,some 100,some 150,some 290] do
          let a := {left x with body.eligible := m}
          let b := {right y with body.eligible := 160}
          for k in [:10] do
            let rows := match k with
              | 0 => [a,b]
              | 1 => [b,a,b,a]
              | 2 => [a,{a with value := none},b]
              | 3 => [a,b,{a with value := some 30}]
              | 4 => [a,{b with key := "A"}]
              | 5 => [a,{a with key := "B"}]
              | 6 => [a,{b with body.pool := "особая"}]
              | 7 => [a,b,{a with body.paid := 451}]
              | 8 => [a,b,{a with body.pool := "особая"}]
              | _ => [a,b,{a with body.eligible := 99}]
            output (ledger prior) rows
  for prior in [0,50,290] do
    let ns := amounts (BookCaseKey.second 15) (freeze false) key file history 20
      (receipts none none) (ledger prior) [()] none
    IO.println (toString ns)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=admitted=live=0
for d,p,x,y in product([14,15,20,25,26],[0,50,290,291],[None,0,140,290],[None,100,150,290]):
    valid=15<=d<=25 and any((x is None or x==i) and (y is None or y==290-p-i) for i in range(291-p))
    assert next(results).strip()==str(valid).lower(),(d,p,x,y)
    n+=1
    live+=valid
for p,m,x,y,k in product([0,50,290,291],[0,80,290,450,451],[None,0,30,140,290],[None,0,100,150,290],range(10)):
    s=next(results).strip()
    t=min(290-p,m+(0 if k==6 else 160))
    valid=p<=290 and m<=450 and k not in (4,5,7,8,9)
    choices=[]
    if valid:
        for i in range(m+1):
            j=t-i if k!=6 else min(290-p,160)
            if i>t or (k==6 and i!=t) or j<0 or j>160: continue
            if (x is None or x==i) and (y is None or y==j) and (k!=3 or i==30): choices.append((i,j))
    if choices:
        paid=450 if k==6 else 900
        gross=m if k==6 else m+160
        nums=list(map(int,s.split()))
        assert nums[:5]==[paid,gross,t,paid-t,290-p-t] and tuple(nums[5:]) in choices,(p,m,x,y,k,s)
        admitted+=1
    else: assert s=='no',(p,m,x,y,k,s)
    n+=1
for p in [0,50,290]:
    assert json.loads(next(results))==list(range(290-p,-1,-1))
assert next(results,None) is None
print('indemnity320',n,'joint',live,'allocations',admitted,'ranges',3)
PY
