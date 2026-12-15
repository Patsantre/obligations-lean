#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookWarningCutsComplete
open Obligations Obligations.Audit Surety BookWarningCuts

def trial (a cash evidence aware hold mode track : Nat) : IO Unit := do
  let n := match evidence with
    | 0 => notice
    | 1 => {notice with evidenceSent := .received 15}
    | 2 => {notice with reportedToSurety := .undelivered}
    | _ => {notice with noticeToDebtor := .undelivered}
  let info : PaymentNotice := ⟨true,.received 16,decide (aware = 1),decide (aware = 2)⟩
  let es : List BookWarning.Transfer := match track with
    | 0 => []
    | 1 => [⟨16,.creditorToSurety,3⟩]
    | 2 => [⟨16,.debtorToSurety,4⟩,⟨17,.creditorToDebtor,4⟩]
    | 3 => [⟨16,.debtorToSurety,1⟩,⟨17,.creditorToSurety,1⟩]
    | _ => [⟨16,.debtorToSurety,1⟩,⟨17,.creditorToDebtor,2⟩]
  let p := min cash (20-a)
  let less := min p (20-hold)
  let w : File := ⟨a,cash,p,info,es,⟨.suspendedPrice hold,n⟩,
    if mode = 1 then less else p,if mode = 2 then p else less,none⟩
  let b := BookSuretyCuts.contract true true 2
  let ok := check b 1 1 0 20 15 w
  IO.println ok

def main : IO Unit := do
  for a in [0,5,10,20] do
    for cash in [0,5,15,25] do
      for evidence in [:4] do
        for aware in [:3] do
          for hold in [0,14,19] do
            for mode in [:3] do
              for track in [:5] do
                trial a cash evidence aware hold mode track
  for a in [0,5,10,20] do
    for p in [0,5,10,12] do
      for n in [0,1,3,6,11] do
        for cap in [0,1,10] do
          for cash in [0,5,10,15,20] do
            let r := {receipts with offeredCash := cash, toSurety := n, inherited := cap}
            IO.println (inspectOrder r 16 p a (BookSuretyCuts.contract true true 2)
              1 1 0 20 BookPenaltyCuts.sample)

  for delivered in [:5] do
    for hold in [0,10,14,20] do
      for original in [0,10,20,30] do
        let journal := BookExchangeCuts.afterSale [⟨.provider,2,delivered⟩]
        let w := {file with original := some original,defence := ⟨.suspendedPrice hold,notice⟩}
        IO.println (priceCheck BookDepositCuts.reversed BookSynallagma.sale journal 1 BookPenaltyCuts.sample w)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=ok=diff=0
for args in itertools.product((0,5,10,20),(0,5,15,25),range(4),range(3),(0,14,19),range(3),range(5)):
    a,cash,evidence,aware,hold,mode,track=args
    p=min(cash,20-a)
    duplicate=min(20,cash)-p
    less=min(p,20-hold)
    paths=[True,duplicate>=3,duplicate>=4,False,False]
    observed=(less if mode==1 else p,p if mode==2 else less)
    claims=[(p,less),(less,less),(p,p),(less,less)][evidence]
    accepts=duplicate>0 and aware==0 and paths[track] and observed==claims
    value=next(rows).strip()
    assert value==str(accepts).lower(),(args,value,accepts)
    count+=1
    ok+=accepts
    diff+=accepts and claims[0]!=claims[1]
total=ordered=excluded=0
for args in itertools.product((0,5,10,20),(0,5,10,12),(0,1,3,6,11),(0,1,10),(0,5,10,15,20)):
    a,p,n,cap,cash=args
    orders=set()
    for u in range(17):
        if not (0<=10-u<=4 and p<=16-u):continue
        for early in range(cash+1):
            creditor=max(0,21-p-early)
            surety=min(2+p,max(0,12-creditor))
            if surety==n and min(2+p-n,10)==cap:orders.add(early)
    hit=any(early>=a for early in orders)
    value=next(rows).strip()
    assert value==str(hit).lower(),(args,value,orders)
    total+=1
    ordered+=hit
    excluded+=bool(orders) and not hit
assert count==8640 and total==1200 and diff>0 and excluded>0 
prices=accepted=0
for delivered,hold,original in itertools.product(range(5),(0,10,14,20),(0,10,20,30)):
    expected=original==20 and hold==min(20,10*(4-delivered))
    value=next(rows).strip()
    assert value==str(expected).lower(),(delivered,hold,original,value)
    prices+=1
    accepted+=expected
assert prices==80 and accepted==5 and next(rows,None) is None
print('warningcuts',count,ok,diff,total,ordered,excluded,prices,accepted)
PY
