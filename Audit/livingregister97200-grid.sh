#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLivingRegisterComplete
open Obligations Obligations.Audit BookLivingRegister PaymentAllocation MaintenancePayments

def choice : Nat → Direction Side
  | 0 => .absent
  | 1 => .late
  | 2 => .atPayment .first
  | 3 => .atPayment .second
  | 4 => .promptlyAfter .first
  | _ => .promptlyAfter .second

def showRow (z : Snapshot) : String :=
  match z.journal,z.first,z.second with
  | .known l,.known a,.known b => s!"{l.credited.first} {l.credited.second} {l.unapplied} {a} {b}"
  | .pending .advanceNeedsTerms,.pending .advanceNeedsTerms,.pending .advanceNeedsTerms => "A"
  | .pending .paymentsOutOfOrder,.pending .paymentsOutOfOrder,.pending .paymentsOutOfOrder => "O"
  | _,_,_ => "?"

def main : IO Unit := do
  for mode in rules do
    for amt in [0,1,15,16,20,50] do
      for sel in [:6] do
        for prev in [:6] do
          let ts := (List.range prev).map fun i => transfer
            (BookYieldRegister.sample {BookYieldRegister.base with paid := i+2},one.2) (some i)
          for date in [none,some 0,some 1,some 2,some 3,some 4] do
            for day in [:5] do
              for term in [0,10,16,19,22] do
                let a := {award with first := {award.first with amountByTerms := some term}}
                let x : Case := (BookYieldRegister.sample {BookYieldRegister.base with paid := amt},
                  ⟨a,ts,choice sel⟩)
                IO.println (showRow (observed (file x mode date) day))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=advance=order=extra=0
for mode,amt,sel,prev,date,day,term in itertools.product(range(3),[0,1,15,16,20,50],range(6),range(6),[None,0,1,2,3,4],range(5),[0,10,16,19,22]):
    gross=[max(15,term) if mode==2 else 15,15 if mode else 10]
    used=[0,0]
    rest=last=0
    due=[1,3]
    for i,n,s in [(k,k+2,0) for k in range(prev)]+[(date,amt,sel)]:
        if i is None or i>day: continue
        if i<last:
            expected="O"
            order+=1
            break
        last=i
        if s>=2 and i<due[s%2]:
            expected="A"
            advance+=1
            break
        for k in ([0,1] if s<2 else [s%2]):
            if due[k]<=i:
                credit=min(n,gross[k]+1-used[k])
                used[k]+=credit
                n-=credit
        rest+=n
    else:
        claims=[min(gross[k],gross[k]+1-used[k]) if day>=due[k] else 0 for k in range(2)]
        expected=' '.join(map(str,[*used,rest,*claims]))
        extra+=rest>0
    actual=next(rows).strip()
    assert actual==expected,(mode,amt,sel,prev,date,day,term,actual,expected)
    count+=1
assert count==97200 and next(rows,None) is None
print("livingregister97200",count,advance,order,extra)
PY
