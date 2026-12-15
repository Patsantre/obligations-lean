#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookQueuePeriodsComplete
open Obligations.PaymentComponents Obligations.Audit.BookQueuePeriods
open Obligations Obligations.Audit BookLivingRegister PaymentAllocation MaintenancePayments

def choice : Nat → Direction Side
  | 0 => .absent
  | 1 => .late
  | 2 => .atPayment .first
  | 3 => .atPayment .second
  | 4 => .promptlyAfter .first
  | _ => .promptlyAfter .second

def orders : List Priority := [
  statutory,⟨.costs,.principal,.useInterest,by decide⟩,
  ⟨.useInterest,.costs,.principal,by decide⟩,⟨.useInterest,.principal,.costs,by decide⟩,
  ⟨.principal,.costs,.useInterest,by decide⟩,⟨.principal,.useInterest,.costs,by decide⟩]

def display : Line → String
  | .pending .advanceNeedsTerms => "A"
  | .pending .paymentsOutOfOrder => "O"
  | .known none => "-"
  | .known (some (c,b)) => s!"{c}/{b.costs}/{b.principal}/{b.total}"
  | _ => "?"

def main : IO Unit := do
  for mode in rules do
    for amt in [0,1,15,16,20,50] do
      for sel in [:6] do
        for prev in [0,2,4] do
          let ts := (List.range prev).map fun i => transfer
            (BookYieldRegister.sample {BookYieldRegister.base with paid := i+2},one.2) (some i)
          for date in [none,some 2,some 3] do
            for day in [2,3,4] do
              for c in [0,1,5,10,15,20] do
                let a := {award with first := {award.first with collectionCosts := c}, second := {award.second with collectionCosts := c}}
                let x : Case := (BookYieldRegister.sample {BookYieldRegister.base with paid := amt},
                  ⟨a,ts,choice sel⟩)
                for o in orders do
                  let f := file x mode date
                  IO.println (display (line f o .first day) ++ " " ++ display (line f o .second day))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=advance=order=changes=0
for mode,amt,sel,prev,date,day,c in itertools.product(range(3),[0,1,15,16,20,50],range(6),[0,2,4],[None,2,3],[2,3,4],[0,1,5,10,15,20]):
    gross=[19 if mode==2 else 15,15 if mode else 10]
    used=[0,0]
    last=0
    due=[1,3]
    error=None
    for i,n,s in [(k,k+2,0) for k in range(prev)]+[(date,amt,sel)]:
        if i is None or i>day: continue
        if i<last:
            error="O"
            break
        last=i
        if s>=2 and i<due[s%2]:
            error="A"
            break
        for k in ([0,1] if s<2 else [s%2]):
            if due[k]<=i:
                credit=min(n,gross[k]+c-used[k])
                used[k]+=credit
                n-=credit
    for o in itertools.permutations(range(3)):
        def calc(k):
            if error: return error
            if day<due[k]: return "-"
            parts=[c,0,gross[k]]
            p=used[k]
            for j in o:
                amount=min(p,parts[j])
                parts[j]-=amount
                p-=amount
            assert p==0
            return f"{c}/{parts[0]}/{parts[2]}/{sum(parts)}"
        expected=calc(0)+" "+calc(1)
        actual=next(rows).strip()
        assert actual==expected,(mode,amt,sel,prev,date,day,c,o,actual,expected)
        if o==(0,1,2): baseline=actual
        diff=not error and o.index(2)<o.index(0) and c>0 and any(0<used[j]<gross[j]+c for j in range(2))
        assert (actual!=baseline)==diff
        changes+=diff
        count+=1
        advance+=error=="A"
        order+=error=="O"
assert count==104976 and next(rows,None) is None
print("queueperiods104976",count,advance,order,changes)
PY
