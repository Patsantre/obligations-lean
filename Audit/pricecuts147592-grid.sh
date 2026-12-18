#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPriceCutsComplete
open Obligations Obligations.Audit BookPriceCuts BookAssetCuts BookPaperCuts ClaimTransfer
def main : IO Unit := do
  for law in [false,true] do
    for early in [false,true] do
      for pass in [false,true] do
        IO.println (match statement (chainOf law early pass) with
          | .ok (5,b,c,some l) => s!"{b} {c} {l.misdirected} {l.forwarded} {l.possibleAssigned}"
          | _ => "error")
  for n in [:8] do
    for m in [:8] do
      IO.println (match settle (contract n) (papers m) last with
        | .ok (p,.contract,doc) => s!"{p.balance.getD 99} {p.excess.getD 99} {doc.id}"
        | _ => "error")
      IO.println (match calendar n m with
        | .ok (.paidPrice,.ok (some t)) => t.withinDay
        | .ok (.waitingForPrice,.ok none) => 0
        | _ => 99)
      for early in [false,true] do
        for pass in [false,true] do
          for x in [:8] do
            for y in [:8] do
              for d in [:3] do
                for z in [:3] do
                  IO.println (if BookPriceCuts.accept early pass n m x y d z then 1 else 0)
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
bits=range(2)
for law,e,p in itertools.product(bits,repeat=3):
    same((1-e)*(1-p),e*(1-p),(1-e)*(1-p),p,1-e)
R=range(8)
for n,m in itertools.product(R,repeat=2):
    same(max(n-m,0),max(m-n,0),92)
    same(1 if n==0 else 4 if m>=n else 0)
    seen={}
    for e,p,x,y,d,z in itertools.product(bits,bits,R,R,range(3),range(3)):
        owed={max(e+q-p,0) for q in range(2-e)}
        ok=(x==max(n-m,0) and y==max(m-n,0) and d==(1-e)*(1-p) and z in owed)
        same(int(ok))
        if ok:
            valid+=1
            seen.setdefault((d,z),set()).add((e,p))
    assert seen=={(0,0):{(0,1),(1,1)},(1,0):{(0,0)},(1,1):{(0,0)},(0,1):{(1,0)}}
assert next(rows,None) is None and count==147592 and valid==320
print('pricecuts',count,valid)
PY
