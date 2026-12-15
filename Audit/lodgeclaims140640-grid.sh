#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLodgeClaimsComplete
open Obligations Obligations.Audit BookLodgeClaims BookLodgeTrace BookImpute Deposit
def main : IO Unit := do
  let base := binary 7 7 false false
  let pairs := [firstFree,secondFree,base,
    {base with notice := .sent .oral .first (some true) .during},
    {base with notice := .sent .written .second (some true) .prompt},
    {base with notice := .sent .written .second none .prompt},
    {base with notice := .sent .written .first (some true) .late},
    {base with timing := none}]
  let histories : List Rows := [[],[(9,.debtorAsks)],[(9,.debtorAsks),(10,.refundDebtor)],
    [(9,.creditorAsks),(10,.payCreditor)],[(9,.creditorAsks),(10,.debtorAsks),(10,.payCreditor)],
    [(10,.creditorAsks),(9,.notifyCreditor)],[(11,.notifyCreditor)],[(9,.notifyCreditor)]]
  for b in [PaymentAllocation.Amounts.mk 150 140,⟨0,0⟩,⟨0,140⟩,⟨150,0⟩,⟨100,100⟩,⟨2^96,2^96⟩] do
    for n in [0:293] do
      for p in pairs do
        for j in [0:10] do
          let f := sampleFile n (histories.getD j [])
          let f := if j == 8 then {f with basis := .legal ⟨false,false,false,false,true,false⟩}
            else if j == 9 then {f with lodged := 7} else f
          match compute f p b with
          | none => IO.println "-"
          | some r =>
            let payee := match r.incomeTo with
              | some (.creditor,2) => "C"
              | some (.debtor,2) => "D"
              | none => "H"
              | _ => "?"
            IO.println s!"{r.posted.first} {r.posted.second} {r.due.first} {r.due.second} {payee}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=dict(H=0,D=0,C=0,rejected=0)
for (a,b),n,p,j in product([(150,140),(0,0),(0,140),(150,0),(100,100),(2**96,2**96)],range(293),range(8),range(10)):
    exp='-'
    if 0<n<=a+b and j in (0,1,2,3,7) and p not in (5,7):
        first=None
        if p==0:first=min(n,a)
        if p==1:first=max(n-b,0)
        if p in (2,6) and n*a%(a+b)==0:first=n*a//(a+b)
        if p==3 and n<=a:first=n
        if p==4 and n<=b:first=0
        if first is not None:
            second=n-first
            status={2:'D',3:'C'}.get(j,'H')
            x,y=(a,b) if j==2 else (a-first,b-second)
            exp=f'{first} {second} {x} {y} {status}'
    got=next(rows)
    assert got==exp,(a,b,n,p,j,got,exp)
    counts['rejected' if got=='-' else status]+=1
assert next(rows,None) is None and sum(counts.values())==140640
print('lodgeclaims140640',*counts.values())
PY
