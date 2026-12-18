#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLossCutsComplete
open Obligations Obligations.Audit BookLossCuts Penalty
def main : IO Unit := do
  let choices := [DamagesRule.offset,.exclusive,.cumulative,.choosePenalty,.chooseLoss]
  for s in [:2501] do
    for r in choices do
      IO.println (match report r s 26 with
        | .ok (q,a,b,x,y) => s!"{q} {a} {b} {x} {y}"
        | _ => "error")
  for i in [:101] do
    for j in [:101] do
      IO.println (if BookSpread.check (paired (20*i) (20*j)) then 1 else 0)
  let values := [0,1,499,500,599,600,601,1999,2000,2100]
  for rule in choices do
    for x in values do
      for y in values do
        for a in values do
          for b in values do
            IO.println (if BookLossCuts.accept 1400 600 rule x y a b then 1 else 0)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=0
def same(*v):
    global count
    count+=1
    real=next(rows).strip()
    assert real==' '.join(map(str,v)),(count,real,v)
for s in range(2501):
    a=900+max(0,2*1300+2*s-4*1000)
    loss=a+500-200
    same(0,a,300,2000,max(loss-2000,0))
    same(0,0,0,2000,0)
    same(0,a,300,2000,loss)
    same(0,0,0,2000,0)
    same(0,a,300,0,loss)
possible={(max(0,s-700),max(0,2000-s)) for s in range(2701)}
for i,j in itertools.product(range(101),repeat=2):
    same(int((i*20,j*20) in possible))
values=[0,1,499,500,599,600,601,1999,2000,2100]
for rule in range(5):
    for x,y,a,b in itertools.product(values,repeat=4):
        fine,loss=2000-x,600-y
        if fine<0:
            loss+=fine
            fine=0
        if loss<0:
            fine+=loss
            loss=0
        ok=rule==0 and (a,b)==(max(0,fine),loss)
        same(int(ok))
        valid+=ok
assert next(rows,None) is None and count==72706
print('losscuts',count,valid)
PY
