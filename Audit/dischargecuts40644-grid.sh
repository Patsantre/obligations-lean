#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDischargeCutsComplete
open Obligations Obligations.Audit Surety BookDischargeCuts

def policy : Nat → Facts Nat Nat
  | 0 => regular
  | 1 => lapse
  | 2 => full
  | 3 => incomplete
  | 4 => pending
  | 5 => rejected
  | 6 => revised
  | 7 => transfer
  | 8 => {regular with ending := .debtorLiquidated ⟨16,2⟩, filings := [notice 15]}
  | 9 => {regular with ending := .debtorLiquidated ⟨15,2⟩, filings := [notice 15]}
  | 10 => {regular with duration := .fixed ⟨1,1,14,by decide⟩}
  | _ => {regular with ending := .debtDischarged 16}

def code : Status → Nat
  | .firm n => n
  | .ended => 50
  | .uncertain n extra => 100+n*100+extra
  | _ => 9999

def trial (mode n a cash : Nat) : IO Unit := do
  let f := policy mode
  let current := [0,14,19][n]!
  let loss := {bond.loss with current := ⟨current,0⟩}
  let w := {BookWarningCuts.verified with debtorCash := a, suretyCash := cash}
  let p := BookWarningCuts.pair bond 1 1 0 20 15 w
  let review := code (status f p.opening {} loss 15)
  let x := code (status f p.opening {} loss 16)
  let y := code (status f (BookChronology.first p) {} loss 16)
  let old := check f p loss 15 20 review
  for refund in [1,3,5,8] do
    let revisedOK := corrected f loss p 15 20 review w.notice
      [⟨16,.creditorToSurety,refund⟩] (min cash (20-a))
    IO.println s!"{review} {x} {y} {old} {revisedOK}"

def main : IO Unit := do
  for mode in [:12] do
    for n in [:3] do
      for a in [0,5,10,14,20] do
        for cash in [5,10,15,18,24] do trial mode n a cash
  for cash in [:21] do
    for x in [:21] do
      for y in [:21] do
        for r in [1,3,8,16] do
          let u : PaymentSplit := ⟨y,cash-y,r⟩
          IO.println (decide (matchesSplit cash x y u))

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=old=repairs=changed=pending=0
for args in itertools.product(range(12),(0,14,19),(0,5,10,14,20),(5,10,15,18,24),(1,3,5,8)):
    mode,current,a,cash,refund=args
    def balance(day,paid):
        if mode==7:return 50
        if mode in (5,10) or mode in (1,11) and day==16:return 0
        amount=max(0,(15 if mode==9 or (mode in (3,8) and day==16) else 20)-paid)
        value=amount-min(19,amount)+min(current,amount)
        if (mode==9 or (mode==4 and day==16)) and value:return 100+value
        return value
    review,x,y=balance(15,0),balance(16,0),balance(16,a)
    raw=min(cash,20-a)
    repeat=min(cash,20)-raw
    good=mode not in (7,8,9,11) and max(review,x,y)<50
    new=min(cash,y)
    duplicate=max(0,min(cash,x)-new)
    agrees=good and repeat>0 and (raw,repeat)==(new,duplicate) and balance(16,a+raw)==0
    fixes=good and raw==new and refund<=duplicate and balance(16,a+new)==0
    expected=[str(review),str(x),str(y),str(agrees).lower(),str(fixes).lower()]
    result=next(rows).split()
    assert result==expected,(args,result,expected)
    count+=1
    old+=agrees
    repairs+=fixes
    changed+=fixes and not agrees
    pending+=max(review,x,y)>=100
checks=0
for cash,x,y,r in itertools.product(range(21),range(21),range(21),(1,3,8,16)):
    credit=min(cash,y)
    expected=credit==y and min(cash,x)-credit==r
    assert next(rows).strip()==str(expected).lower(),(cash,x,y,r)
    checks+=1
assert count==3600 and changed>0 and checks==37044 and next(rows,None) is None
print("dischargecuts",count,old,repairs,changed,pending,checks)
PY
