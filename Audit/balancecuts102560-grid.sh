#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBalanceCutsComplete
open Obligations Obligations.Audit BookBalanceCuts
def main : IO Unit := do
  let vals := [0,1,99,100,149,150,200,350,550,900]
  for i in vals do
    for n in vals do
      let r := rest i n
      IO.println s!"{r.interest} {r.penalty} {r.damages} {r.total}"
      for a in vals do
        for b in vals do
          for x in vals do
            IO.println (if BookBalanceCuts.accept i n a b x then 1 else 0)
  for t in [:40] do
    let order := Damages.IndividualDelivery.creationCandidates [false,true] (low t) (high t)
    IO.println s!"{order.contains false} {order.contains true}"
  for n in [:20] do
    for r in [:121] do
      let a := (BookRepair.run 100 80 n r false).toOption.getD 999
      let b := (BookRepair.run 100 80 n r true).toOption.getD 999
      IO.println s!"{a} {b}"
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
    assert real==' '.join(map(str,v)).lower(),(count,real,v)
vals=[0,1,99,100,149,150,200,350,550,900]
for i,n in itertools.product(vals,repeat=2):
    loss=500+max(150-i,0)
    x=max(i-max(n-loss,0),0)
    y=max(loss-n,0)
    same(x,0,y,x+y)
    for a,b in itertools.product(vals,repeat=2):
        possible={max(x+y-a-b+j,0) for j in range(min(a,b)+1)}
        for amount in vals:
            ok=i>=100 and amount in possible
            same(int(ok))
            valid+=ok
for t in range(40):
    same(any(day<=t for day in range(21,25)),any(t<=day for day in range(21,25)))
for n,r in itertools.product(range(20),range(121)):
    same(max(80-r,0)+n,max(80+n-r,0))
assert next(rows,None) is None and count==102560
print('balancecuts',count,valid)
PY
