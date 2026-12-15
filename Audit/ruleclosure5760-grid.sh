#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRuleClosureComplete
open Obligations Obligations.Audit BookJointRecords BookLodgeClaims BookLodgeScale
open BookFill.Sales.Timed.OrderAudit.FromForm.Common.Union.Calendar.Court.Recovered
def main : IO Unit := do
  for n in [0,1,499,500,999,1000,1001,2000,1000000,1000001] do
    for ok in [false,true] do
      let e : BookEarlySale.Edit := ⟨1100+n,ok,by omega⟩
      let charge := ((BookEarlySale.assess e).toOption.map (·.amount)).getD 0
      for j in [0,400,401,500,750,899,999,1000] do
        for k in [0,50,150,151] do
          for seen in [none,some false,some true] do
            for npaid in [144,150,151] do
              let w := (k,message BookLodgeScale.equal .first seen)
              let h := {full with edit := e, cash := n+j, versions := [w], file := sampleFile npaid []}
              match pool h with
              | [] => IO.println s!"{charge} gap"
              | [u] =>
                let a := u.answer
                let stage := match a.category with
                  | .paid => 0
                  | .unchanged => 1
                  | .revise => 2
                  | .absent => 3
                let left := BookEarlySale.awardDue e (n+j) k
                let r := a.result
                let rows := [Record.credit k k,.remaining left left,.stage a.category,.phase .held,
                  .order (if seen == some true then .only .first else .proportional),baseline h]
                if !(rows.all (fun q => accepts h q u)) then throw (IO.userError "rule")
                IO.println s!"{charge} {left} {stage} {a.multiplier} {r.posted.first} {r.posted.second} {r.due.first} {r.due.second}"
              | _ => throw (IO.userError "duplicate")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0]*5
for n,consent,j,k,seen,p in product([0,1,499,500,999,1000,1001,2000,1000000,1000001],
        [False,True],[0,400,401,500,750,899,999,1000],[0,50,150,151],[None,False,True],[144,150,151]):
    row=next(rows).split()
    charge=3+Fraction(n,1000)
    assert int(row[0])==(charge if charge.denominator==1 else 0)
    if charge.denominator!=1 or j>=1000 or k>150 or seen is None or (seen and p>150):
        assert row[1:]==['gap'],(n,j,k,seen,p,row)
        counts[0 if charge.denominator!=1 else 1]+=1
        continue
    left=max(0,900-max(400,j)-k)
    stage=0 if left==0 else 1 if left==350 else 2
    x=Fraction(p) if seen else Fraction(p*150,290)
    m=x.denominator
    assert list(map(int,row[1:]))==[left,stage,m,m*x,m*(p-x),m*(150-x),m*(140-p+x)],(n,j,k,seen,p,row)
    counts[2+stage]+=1
assert next(rows,None) is None and all(counts) and sum(counts)==5760
print('ruleclosure5760',*counts)
PY
