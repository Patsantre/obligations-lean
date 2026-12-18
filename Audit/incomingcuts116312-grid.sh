#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookIncomingCutsComplete
open Obligations Obligations.Audit BookIncomingCuts BookAssetCuts DebtAssumption
def main : IO Unit := do
  for l in [false,true] do
    for e in [false,true] do
      for p in [false,true] do
        IO.println (match bring l e p with
          | .ok src => (src.carried.map (fun (row : ClaimTransfer.Entry Nat (DebtAssumption.Posting Nat Nat BookAssentCuts.Item)) => match row.event with
              | .external r => r.units
              | _ => 100)).foldl (· + ·) 0
          | _ => 99)
  for e in [false,true] do
    for p in [false,true] do
      for prior in [false,true] do
        for t in [Surety.Moment.mk 50 0,⟨50,1⟩,start,last] do
          IO.println (match read (file e p prior) t with
            | .ok (b,.noConsent,.originalOnly,none) => s!"{b} 0"
            | .ok (b,.awaitingNotice,.originalOnly,none) => s!"{b} 1"
            | .ok (b,.notYetEffective,.originalOnly,none) => s!"{b} 2"
            | .ok (b,.transferred,.replacement,some m) => s!"{b} {m.withinDay + 1}"
            | _ => "error")
        for mine in [false,true] do
          for q in [:13] do
            for n in [:13] do
              IO.println (match offset e p prior mine q n with
                | .ok ⟨.ownClaim,x,y⟩ => s!"1 {x} {y}"
                | .ok ⟨.belongsToAnother,x,y⟩ => s!"0 {x} {y}"
                | _ => "error")
              for x in [:3] do
                for y in [:14] do
                  IO.println (if BookIncomingCuts.accept e p mine q n x y then 1 else 0)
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
for l,e,p in itertools.product(bits,repeat=3):
    same(e+(1-e)*p)
for e,p,prior in itertools.product(bits,repeat=3):
    b=(1-e)*(1-p)
    same(1-e,prior)
    same(1-e,2)
    same(1-e,3)
    same(b,3)
    for mine,q,n in itertools.product(bits,range(13),range(13)):
        used=min(b,q,n) if mine else 0
        same(mine,b-used,q-used)
        for x,y in itertools.product(range(3),range(14)):
            ok=(x,y)==(b-used,q-used)
            same(int(ok))
            valid+=ok
assert next(rows,None) is None and count==116312 and valid==2704
print('incomingcuts',count,valid)
PY
