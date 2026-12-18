#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAssentCutsComplete
open Obligations Obligations.Audit BookAssentCuts BookAssetCuts BookPaperCuts ClaimTransfer

def main : IO Unit := do
  for excluded in [false,true] do
    for intent in [false,true] do
      for q in [none,some 0,some 1,some 2,some 100] do
        let v := titleAt (insurance excluded intent q)
        IO.println (match v with
          | .ok (.passed,4,1) => 1
          | .ok (.noEvent,2,1) => 0
          | .error .allocation => 2
          | _ => 99)
        for n in [:31] do
          for x in [:17] do
            for met in [false,true] do
              IO.println (if check excluded intent q n x met then 1 else 0)
  for n in [0,1,14,15,16,60,130] do
    for x in [:65] do
      for y in [:65] do
        let c := termsFor n x y
        let some (gap,bad,good) := (status c).toOption | throw (IO.userError "review")
        let some (.passed,4,1) := (saleTitle c).toOption | throw (IO.userError "title")
        let some f := (prepare c).toOption | throw (IO.userError "file")
        let some (a,b) := (charge f x y).toOption | throw (IO.userError "sale")
        let some (p,q) := (charge subrogated x y).toOption | throw (IO.userError "law")
        IO.println s!"{gap} {bad} {good} {a} {b} {p} {q}"
  for b in [false,true] do
    for t in [tick 3,⟨50,1⟩,last] do
      let some (x,y,e) := (vote b t).toOption | throw (IO.userError "assent")
      IO.println s!"{x.length} {y.length} {if e == .ordinary then 0 else 1}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=0
def same(*args):
    global count
    line=next(rows).strip()
    assert line==' '.join(map(str,args)).lower(),(count,args,line)
    count+=1
for excluded,intent,q in itertools.product([False,True],[False,True],[None,0,1,2,100]):
    allowed=intent or not excluded
    same(0 if not allowed or q==0 else 1 if q==1 else 2)
    for n,gap,met in itertools.product(range(31),range(17),[False,True]):
        ok=allowed and q==1 and n-min(15,n)==gap and (gap==0)==met
        valid+=ok
        same(int(ok))
for n,x,y in itertools.product([0,1,14,15,16,60,130],range(65),range(65)):
    paid=x+y
    same(max(0,n-paid),n>paid,n<=paid,max(0,60-paid),max(0,paid-60),0,0)
for limited,t in itertools.product([False,True],[0,1,2]):
    needed={7} if limited else {7,8}
    missing=needed-({7} if t else set())
    same(len(needed),len(missing),int(bool(missing)))
assert next(rows,None) is None and count==50681 and valid==93
print('assentcuts',count,valid)
PY
