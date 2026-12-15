#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookJointRecordsComplete
open Obligations Obligations.Audit BookJointRecords BookLodgeClaims BookLodgeScale
open BookFill.Sales.Timed.OrderAudit.FromForm.Common.Union.Calendar.Court.Recovered
def main : IO Unit := do
  let archive := [full,correlated,fiveCases,{full with file := sampleFile 144 []},
    {full with file := sampleFile 144 [(9,.debtorAsks),(10,.refundDebtor)]},
    {full with file := sampleFile 144 [(9,.creditorAsks),(10,.payCreditor)]},
    {full with cash := 800},{full with versions := []},{full with cash := 1000},
    {full with paid := false},{full with file := sampleFile 151 []},
    {full with file := sampleFile 145 [(9,.payCreditor)]}]
  for h in archive do
    let xs := pool h
    let rows := [lowerK,lowerDebt,changed,floorPrice,ceilingPrice,
      Record.credit 49 150,Record.remaining 349 500,Record.band .loss 2044 2044 29,
      Record.order .proportional,Record.phase .held]
    for mask in [0:1024] do
      let qs := ((List.range 10).filter (fun i => mask / (2^i) % 2 == 1)).map (fun i => rows.getD i changed)
      match diagnose (accepts h) xs qs with
      | none => IO.println "ok"
      | some conflict =>
        IO.println (String.join (rows.map (fun q => if q ∈ conflict then "1" else "0")))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0]*6
ok=0
for j in range(12):
    choices=list(product(range(151),('equal','only')))
    if j==1:choices=[(0,'equal'),(150,'equal'),(50,'left'),(50,'right')]
    if j==2:choices=[(48,'equal'),(52,'equal'),(50,'equal'),(49,'left'),(51,'right')]
    if j in (7,8,9,11):choices=[]
    masks=set()
    for k,o in choices:
        n=144 if j in (3,4,5) else 151 if j==10 else 145
        if o=='only' and n>150:continue
        one=Fraction(n*150,290) if o=='equal' else max(0,n-140) if o=='right' else min(150,n)
        x,y=(150,140) if j==4 else (150-one,140-n+one)
        left=max(0,(100 if j==6 else 400)-k)
        hits=[50<=k<=150,350<=left<=500,0<left!=350,75<=x<=150,0<=x<=75,
              49<=k<=150,349<=left<=500,y==Fraction(2044,29),o=='equal',j not in (4,5)]
        masks.add(sum(1<<i for i,b in enumerate(hits) if b))
    def exists(m):return any(m&v==m for v in masks)
    for mask in range(1024):
        got=next(rows)
        assert (got=='ok')==exists(mask),(j,mask,got)
        if got=='ok':
            ok+=1
            continue
        assert len(got)==10
        bad=int(got[::-1],2)
        assert bad&mask==bad and not exists(bad),(j,mask,got)
        assert all(exists(bad^(1<<i)) for i in range(10) if bad&(1<<i)),(j,mask,got)
        n=bad.bit_count()
        assert n <= (5 if j in (1,2) else 3),(j,mask,got)
        counts[n]+=1
assert next(rows,None) is None and all(counts) and ok+sum(counts)==12288
print('jointrecords12288',ok,*counts)
PY
