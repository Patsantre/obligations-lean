#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookNetReceipts
open Obligations.PaymentComponents Obligations.Security
open Obligations.Audit.BookNetReceipts
def orders : List Priority := [statutory,⟨.costs,.principal,.useInterest,by decide⟩,
  ⟨.useInterest,.costs,.principal,by decide⟩,⟨.useInterest,.principal,.costs,by decide⟩,
  first,⟨.principal,.useInterest,.costs,by decide⟩]
def main : IO Unit := do
  let values := [0,50,100,150,400,700,850,900]
  for a in orders do
    for b in orders do
      for x in values do
        for y in values do
          for t in [7,8,9,10] do
            let ps : List Receipt := [⟨8,x,a⟩,⟨9,y,b⟩,⟨9,25,a⟩,⟨10,125,b⟩]
            let d := balance opening t ps
            let n := totalBy (post opening ps) t
            IO.println s!"{d.costs} {d.useInterest} {d.principal} {d.delayInterest} {n} {excess opening t ps}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,permutations
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==9216
orders=list(permutations(range(3)))
cash=[0,50,100,150,400,700,850,900]
seen={}
for line,(a,b,x,y,t) in zip(rows,product(orders,orders,cash,cash,[7,8,9,10])):
    d=[50,100,700,20]
    extra=total=0
    for day,paid,p in [(8,x,a),(9,y,b),(9,25,a),(10,125,b)]:
        if day>t:continue
        total+=paid
        for i in p+(3,):
            credited=min(d[i],paid)
            d[i]-=credited
            paid-=credited
        extra+=paid
    assert list(map(int,line.split()))==d+[700-d[2],extra],(line,d,x,y,t,a,b)
    assert sum(d)+total==870+extra
    seen.setdefault((x,y,t,total),set()).add(d[2])
for (_,_,_,total),vals in seen.items():
    assert (min(vals),max(vals))==(max(700-total,0),max(700-max(total-150,0),0))
    assert (len(vals)==1)==(total==0 or total>=850)
print('net9216',len(rows),'histories_at_date',len(seen),'variable',sum(len(v)>1 for v in seen.values()))
PY
