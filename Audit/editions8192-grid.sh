#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEditionsEvidence
open Obligations.Audit.BookEditionsTests
open Obligations.Audit.BookEditionsCase
open Obligations.Audit.BookAfterCut (early late)
open Obligations.Audit.BookSameData (bill)
def main : IO Unit := do
  let values := [0,200,300,700]
  for d in [3,5,6,7] do
    for x in values do
      for y in values do
        for k in values do
          for change in [false,true] do
            let docs := [doc d 100 [(9,100),(8,x),(8,300),(7,500),(8,y),(8,x),(10,700)]]
            let other := if change then docs ++ [doc 7 100 [(9,k),(9,200)]] else [doc d k []]
            let t := if change then late else early
            for a in [0,100,200,300] do
              for b in [0,100,200,300] do
                let ts := [(early,docs,a),(t,other,b)]
                let p := decision bill [] points .common ts
                let q := decision bill [] points .ordered ts
                let full := Obligations.Audit.BookAfterCutCase.decision _ _ bill [] points .ordered
                  (expand Obligations.Audit.BookEditions.alternatives ts)
                let simple := Obligations.Audit.BookAfterCutCase.decision _ _ bill [] points .common
                  (expand extremes ts)
                IO.println s!"{p} {q} {full} {simple}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results"
python3 - "$tmp/results" <<'PY'
from itertools import product
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==8192
def key(date,claims):
    receipts=[(1,100),(2,1000),(5,300),(9,400)]
    def paid(day):return sum(v for t,v in receipts if t<=day)
    low=upper=same=0
    for day,amount in claims:
        initial=paid(day-1)
        value=min(2100-initial,amount)
        if day==7:same+=value
        else:
            low=max(low,value-paid(date)+initial)
            upper+=value
    return min(500,2100-paid(date)),low,upper,same
def valid(keys,ordered):
    for a,n in keys:
        if not min(a[0],a[1])<=n<=min(a[0],a[2]+a[3]):return False
        for b,m in keys:
            comparable=all(i<=j for i,j in zip(a,b)) if ordered else a==b
            if comparable and n>m:return False
    return True
counts=[0]*4
values=[0,200,300,700]
cases=product([3,5,6,7],values,values,values,[False,True],[0,100,200,300],[0,100,200,300])
for row,(d,x,y,k,change,a,b) in zip(rows,cases):
    # At day 8 the three distinct candidate slots are x, 300, y.
    # At day 9 the first document has been superseded by 100.
    old=sorted({x,300,y})
    first=[(key(8,[(d,m)]),a) for m in old]
    second=([(key(9,[(d,100),(7,m)]),b) for m in {k,200}]
            if change else [(key(8,[(d,k)]),b)])
    all_keys=first+second
    vs=[valid(all_keys,False),valid(all_keys,True),valid(all_keys,True),
        valid([first[0],first[-1]]+second,False)]
    assert row==' '.join(str(v).lower() for v in vs),(row,d,x,y,k,change,a,b,vs)
    counts=[n+int(v) for n,v in zip(counts,vs)]
assert counts[3]>counts[0]
print('editions8192',len(rows),'common',counts[0],'ordered',counts[1],'full_ordered',counts[2],
      'missed_by_endpoints',counts[3]-counts[0])
PY
