#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookExchangeCutsComplete
open Obligations Obligations.Audit Deposit BookSynallagma BookExchangeCuts ReciprocalPerformance

def doc (k principal : Nat) : BookLodgeTrace.File :=
  ⟨.notary,.legal (BookDepositCuts.causeFacts true),4,principal,
    if k = 0 then [] else [(4,.debtorAsks),(k,.refundDebtor)],8,0⟩

def main : IO Unit := do
  for k in [0,4,5,6,7,8] do
    for principal in [7,20] do
      let f := doc k principal
      for n in [:5] do
        for more in [:3] do
          for pay in [0,6,20] do
            for later in [0,5] do
              let j : Journal := [⟨.provider,2,n⟩,⟨.provider,6,more⟩,⟨.customer,3,pay⟩,⟨.customer,5,later⟩]
              for a in [2:8] do
                for b in [a:8] do
                  let u := ceiling sale j f a b
                  let c := if u = 0 then 1 else u
                  let action := exercised sale (rules .proportional) (view j f a) .customer
                    .refuse none (.received a) c b
                  let hit := match action with
                    | .ok z => decide (z = c)
                    | _ => false
                  IO.println s!"{u} {limit sale j f b} {vendor sale j f b} {buyer sale j f b} {hit.toNat}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=miss=valid=positive=0
for k,principal,n,more,pay,later in itertools.product([0,4,5,6,7,8],[7,20],range(5),range(3),[0,6,20],[0,5]):
    def ledger(t):
        price=40
        cash=(pay if t>=3 else 0)+(later if t>=5 else 0)
        if 4<=t and (not k or t<k):
            cash+=principal
        goods=10*(n+(more if t>=6 else 0))
        return min(price,cash),min(price,goods)
    for a in range(2,8):
        for b in range(a,8):
            # Directly inspect every day, irrespective of the date of return.
            history=[ledger(t) for t in range(a,b+1)]
            bound=max(c for c in range(41) if all(m+c<=40 and v+c<=40 for m,v in history))
            cash,goods=history[-1]
            endpoint=min(40-cash,40-goods)
            c=bound or 1
            permitted=int(c<=min(40-history[0][0],40-history[0][1]))
            expected=[bound,endpoint,max(0,goods-cash),max(0,cash-goods)//10,permitted]
            actual=list(map(int,next(rows).split()))
            assert expected==actual,(k,principal,n,more,pay,later,a,b,expected,actual)
            count+=1
            positive+=bound>0
            miss+=endpoint>bound
            valid+=min(40-history[0][0],40-history[0][1],endpoint)>bound
assert count==22680 and next(rows,None) is None
print('exchangecuts',count,positive,miss,valid)
PY
