#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAcrossPayments
open Obligations.Audit.BookAcrossPayments
open Obligations.Audit.BookEditionsTests (doc)
open Obligations.Audit.BookAfterCut (Policy)
def mask (r : Policy) (p : List (Example × Nat)) (a : List Example) :=
  [0,1,100].foldl (fun s w => s*2 + if check r p a w then 1 else 0) 0
def main : IO Unit := do
  let values := [200,300,500,700]
  for d in [3,7] do
    for x in values do
      for y in values do
        let docs := [doc d 900 [(10,100),(9,x),(9,y)]]
        let all := six docs
        let ends := [pVersion docs,sVersion docs]
        for day in [3,7] do
          for k in values do
            for v in ((six [doc day k []]).drop 1).take 2 do
              for n in [0,100,200,300] do
                let p := [(v,n)]
                IO.println s!"{mask .common p all} {mask .common p ends} {mask .ordered p all} {mask .ordered p ends}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,permutations
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==2048,len(rows)
def distribute(order):
    debt=[50,100,700]
    cash=400
    for i in order:
        used=min(cash,debt[i])
        debt[i]-=used
        cash-=used
    return debt[2]
amounts=[distribute(p) for p in permutations(range(3))]
assert sorted(amounts)==[300,300,350,400,450,450]
def key(balance,day,amount):
    if day==7:return balance,0,0,min(amount,700)
    return balance,max(0,amount-(1000-balance)),amount,0
def legal(v,n):
    cap,l,u,same=v
    return min(cap,l)<=n<=min(cap,u+same)
def mask(old,n,keys,ordered):
    if not legal(old,n):return 0
    def below(a,b):return all(x<=y for x,y in zip(a,b)) if ordered else a==b
    # All current versions use one answer, so only comparisons with the old answer matter.
    low=any(below(old,v) for v in keys)
    high=any(below(v,old) for v in keys)
    choices=[m for m in range(501) if (not low or n<=m) and (not high or m<=n)
             and all(legal(v,m) for v in keys)]
    if not choices:return 0
    return 4+2*int(len(choices)>1)+int(choices[-1]-choices[0]>=100)
values=[200,300,500,700]
cases=product([3,7],values,values,[3,7],values,[350,450],[0,100,200,300])
miss=unique=gap=impossible=0
for row,(d,x,y,day,k,prev,n) in zip(rows,cases):
    old=key(prev,day,k)
    keys=[key(b,d,a) for b,a in product(amounts,[x,y])]
    ends=[key(b,d,a) for b,a in product([300,450],[x,y])]
    expected=[mask(old,n,g,r) for r in (False,True) for g in (keys,ends)]
    assert list(map(int,row.split()))==expected,(row,expected,d,x,y,day,k,prev,n)
    assert expected[2]==expected[3]
    miss+=expected[0]!=expected[1]
    unique+=expected[0]==4
    gap+=expected[0]>4
    impossible+=expected[0]==0
assert miss>0
print('across2048',len(rows),'common_unique',unique,'common_gap',gap,'common_none',impossible,
      'common_endpoint_differences',miss,'ordered_endpoint_differences',0)
PY
