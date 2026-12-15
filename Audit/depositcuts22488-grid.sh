#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDepositCutsComplete
open Obligations Obligations.Audit Deposit BookLodgeTrace BookDepositCuts

def event (k : Nat) : Event := match k % 5 with
  | 0 => .notifyCreditor
  | 1 => .creditorAsks
  | 2 => .debtorAsks
  | 3 => .payCreditor
  | _ => .refundDebtor

def basis (k : Nat) : Basis :=
  let flag := fun i => decide (k / 2^i % 2 = 1)
  if k = 64 then .contractualClause else if k = 65 then .jointEscrowApplication
  else .legal ⟨flag 0,flag 1,flag 2,flag 3,flag 4,flag 5⟩

def result (f : File) : Nat :=
  let openDebt := BookCreditorCuts.start 2 20
  match calculate f with
  | none => if admitted f then 98 else 0
  | some d =>
    if d.lastDay > f.asOf then if admitted f then 97 else 0
    else if !admitted f then 96
    else if h : d.principal ≤ openDebt.remaining then
      [0,1,2,3,4].foldl (fun a j =>
        let pos := d.groupPosition openDebt h j 1
        let income := match d.incomePaidTo j 2 .sarbashProposal with
          | some (.creditor,2) => 1
          | some (.debtor,2) => 2
          | _ => 0
        let got := match pos.2 with
          | some r => if r.receiver = 1 ∧ r.credited = f.principal then 1 else 2
          | none => 0
        256*a+pos.1+21*got+63*income) (1+d.notified.toNat)
    else 95

def main : IO Unit := do
  for b in [:66] do
    for v in [Venue.notary,.court true,.court false] do
      for rows in [[],[(2,Event.debtorAsks),(3,.refundDebtor)],
          [(2,.creditorAsks),(3,.payCreditor)],[(2,.notifyCreditor)]] do
        IO.println (result ⟨v,basis b,1,20,rows,3,2⟩)
  for size in [:4] do
    for code in [:15^size] do
      let rows := (List.range size).map fun i =>
        let k := code / 15^i % 15
        (1+k/5,event k)
      for cap in [1,2,3] do
        for p in [7,20] do
          IO.println (result ⟨.notary,basis 17,1,p,rows,cap,2⟩)

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
rows=iter(open(sys.argv[1]))
count=valid=issued=refund=0
def verify(ok,events,cap,p):
    global count,valid,issued,refund
    last=1
    notice=False
    request=0
    paid=returned=9
    for t,e in events:
        if not last<=t<=cap:
            ok=False
        last=t
        if e==0:
            notice=True
        elif min(paid,returned)<9:
            ok=False
        elif e in [1,2]:
            request=max(e,request)
        elif e==3 and request==1:
            paid=t
        elif e==4 and request==2:
            returned=t
        else:
            ok=False
    z=0
    if ok:
        valid+=1
        issued+=paid<9
        refund+=returned<9
        z=1+notice
        for day in range(5):
            remaining=20-(p if 1<=day<returned else 0)
            z=256*z+remaining+21*(day>=paid)+63*((day>=paid)+2*(day>=returned))
    actual=int(next(rows))
    assert actual==z,(events,cap,p,actual,z)
    count+=1
for b in range(66):
    for v in range(3):
        ok=(b==64 and v==0) or (b<64 and v!=2 and b&1 and (b&2 or b&12==12 or b&48))
        for events in [[],[(2,2),(3,4)],[(2,1),(3,3)],[(2,0)]]:
            verify(ok,events,3,20)
for size in range(4):
    for code in range(15**size):
        events=[(k//5+1,k%5) for k in [code//15**i%15 for i in range(size)]]
        for cap in [1,2,3]:
            for p in [7,20]:
                verify(True,events,cap,p)
assert count==22488 and next(rows,None) is None
print("depositcuts",count,valid,issued,refund)
PY
