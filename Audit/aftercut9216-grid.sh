#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAfterCutOrder
open Obligations.Audit.BookAfterCut
open Obligations.Audit.BookAfterCutCase (accepted)
open Obligations.Audit.BookAfterCutOrder (reading)
def main : IO Unit := do
  for day in [3,5,6,7] do
    for learned in [8,9,10] do
      for n in [0,200,500,700] do
        for m in [0,200,500,700] do
          for more in [[],[revised 6 9 300 100],[revised 7 9 100 300]] do
            let docs := revised day learned n m :: more
            let d := reading early docs
            let e := reading late docs
            for a in [0,200,400,500] do
              for b in [0,100,200,300] do
                let ts := [(early,journal 8 docs,a),(late,journal 9 docs,b)]
                IO.println s!"{d.collectible} {d.lower} {d.upper} {d.concurrent} {e.collectible} {e.lower} {e.upper} {e.concurrent} {accepted .common ts} {accepted .ordered ts}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out"
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==9216
def bounds(documents,d):
    receipts=[(1,100),(2,1000),(5,300),(9,400)]
    def paid(t):return sum(v for day,v in receipts if day<=t)
    cap=min(500,2100-paid(d))
    lower=upper=concurrent=0
    for day,known,old,new in documents:
        prior=paid(day-1)
        claim=min(2100-prior,new if known<=d else old)
        if day==7:concurrent+=claim
        else:
            lower=max(lower,claim-(paid(d)-prior))
            upper+=claim
    return cap,lower,upper,concurrent
def legal(t,n):return min(t[0],t[1])<=n<=min(t[0],t[2]+t[3])
ns=[0,200,500,700]
cases=product([3,5,6,7],[8,9,10],ns,ns,[[],[(6,9,300,100)],[(7,9,100,300)]],
              [0,200,400,500],[0,100,200,300])
common=ordered=increase=0
for row,(day,k,n,m,more,a,b) in zip(rows,cases):
    docs=[(day,k,n,m)]+more
    d,e=bounds(docs,8),bounds(docs,9)
    assert d[0]!=e[0]
    c=legal(d,a) and legal(e,b)
    o=c and (b<=a or any(u>v for u,v in zip(e,d)))
    want=' '.join(map(str,d+e))+' '+str(c).lower()+' '+str(o).lower()
    assert row==want,(docs,a,b,row,want)
    common+=c
    ordered+=o
    increase+=o and b>a
print('aftercut9216',len(rows),'common',common,'ordered',ordered,'difference',common-ordered,'increases_allowed',increase)
PY
