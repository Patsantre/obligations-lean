#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSameData
open Obligations.Audit.BookSameData
def inputs := [3,5,6,7].bind fun d => [200,450,700].bind fun n =>
  [false,true].bind fun b => [0,200,300,500].map fun k => (claim d n b,k)
def run {z : Facts} (v w : View z) : IO Unit := do
  for (xs,n) in inputs do
    for (ys,m) in inputs do
      let a := sig v xs
      let b := sig w ys
      let ok := test [(v,xs,n),(w,ys,m)]
      IO.println s!"{a.collectible} {a.lower} {a.upper} {a.concurrent} {b.collectible} {b.lower} {b.upper} {b.concurrent} {ok}"
def main : IO Unit := do
  run firstDay nextDay
  run largeFirst largeNext
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/rows"
python3 - "$tmp/rows" <<'PY'
from itertools import product
import sys
rows=open(sys.argv[1]).read().splitlines()
inputs=list(product([3,5,6,7],[200,450,700],[False,True],[0,200,300,500]))
def docket(cash,x):
    day,amount,formal,_=x
    debt=1000-(cash if day>5 else 0)
    cap=min(500,1000-cash)
    principal=min(debt,amount) if formal else 0
    if day==7:return cap,0,0,principal
    return cap,max(0,principal-(cash if day<=5 else 0)),principal,0
def valid(key,v):
    cap,lo,hi,same=key
    return min(cap,lo)<=v<=min(cap,hi+same)
assert len(rows)==2*len(inputs)**2==18432
ok=clash=0
for row,(cash,x,y) in zip(rows,product([300,700],inputs,inputs)):
    a,b=docket(cash,x),docket(cash,y)
    good=valid(a,x[-1]) and valid(b,y[-1])
    accepted=good and (a!=b or x[-1]==y[-1])
    expected=' '.join(map(str,a+b))+' '+str(accepted).lower()
    assert row==expected,(cash,x,y,row,expected)
    ok+=accepted
    clash+=good and not accepted
print('samedata18432',len(rows),'accepted',ok,'cross_conflicts',clash)
PY
