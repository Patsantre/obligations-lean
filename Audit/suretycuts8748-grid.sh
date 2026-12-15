#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSuretyCutsComplete
open Obligations Obligations.Audit Surety BookSuretyCuts

def scenario (r d limit route parts mode current : Nat) : Bond Nat Nat :=
  let b := contract (decide (mode ≥ 2)) (decide (mode % 2 = 1)) r
  let t := {b.terms with totalPaymentLimit := if limit = 0 then none else some limit
                         route := if route = 0 then .solidary else .subsidiary
                         covers := fun c => match c with
                           | .penalty => decide (parts ≠ 1)
                           | .damages => decide (parts ≠ 2)
                           | _ => true}
  ⟨t,b.ledger ++ [⟨1,15,.damages,d,none⟩],
    ⟨if route = 2 then .pending else .refused,2,false⟩,
    {b.loss with original := ⟨9,2⟩,current := ⟨current,1⟩}⟩

def perform (r d limit route parts mode current loss : Nat) : IO Unit := do
  let b := scenario r d limit route parts mode current
  let c := BookPenaltyCuts.claim []
  let z := {c with hearing := {c.hearing with loss := loss}}
  let mut raw := 0
  for k in [1:6] do
    match b.terms.amount 15 [invoice b 1 1 0 4 loss k] b.ledger (some (1,b.loss)) with
    | .error _ => throw (IO.userError "amount")
    | .ok v => raw := raw*20+v
  let mut mask := 0
  for y in [:16] do
    if accepts b 1 1 0 15 4 z y then mask := mask+2^y
  IO.println s!"{raw} {mask}"

def main : IO Unit := do
  for r in [0,2,5] do
    for d in [0,1,4] do
      for limit in [0,5,10] do
        for route in [:3] do
          for parts in [:3] do
            for mode in [:4] do
              for current in [0,4,10] do
                for loss in [0,3,6] do
                  perform r d limit route parts mode current loss

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=blocked=multi=rel=0
for args in itertools.product((0,2,5),(0,1,4),(0,5,10),range(3),range(3),range(4),(0,4,10),(0,3,6)):
    r,d,limit,route,parts,mode,current,loss=args
    raw=0
    possible=set()
    for k in range(1,6):
        damages=max(0,loss-k)
        gross=4+(max(0,k-r) if parts!=1 else 0)+(max(0,damages-d) if parts!=2 else 0)
        x=[gross,max(0,gross-2),0][route]
        if limit:x=min(x,max(0,limit-r))
        release=0 if mode==1 else max(0,min(7,x)-min(max(0,current-1),x))
        y=x-release
        raw=raw*20+y
        if r<=k and d<=damages:
            possible.add(y)
            rel+=release>0
    result=tuple(map(int,next(rows).split()))
    assert result==(raw,sum(2**y for y in possible)),(args,result,raw,possible)
    count+=1
    blocked+=not possible
    multi+=len(possible)>1
assert count==8748 and multi>0 and rel>0 and next(rows,None) is None
print("suretycuts",count,blocked,multi,rel)
PY
