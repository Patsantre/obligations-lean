#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPointBank
open Obligations.Audit.BookPointLinks
open Obligations.Audit.BookUnified (ledger105)
open Obligations.ClaimTransfer.Statutory (Evidence)
open Obligations.Surety (Moment)

def variant (k : Nat) (x : Receipt) : Receipt :=
  match k with
  | 0 => x
  | 1 => {x with payer := "банк"}
  | 2 => {x with recipient := "иной"}
  | 3 => {x with debt := "иной"}
  | 4 => {x with id := 1}
  | _ => {x with whenPaid := ⟨10,2⟩}

def encode : Option (Option Bool) → Nat
  | none => 0
  | some none => 1
  | some (some false) => 2
  | some (some true) => 3

def main : IO Unit := do
  let times : List Moment := [⟨11,0⟩,⟨12,0⟩,⟨12,1⟩,⟨12,2⟩]
  let replies : List Evidence := [.pending,.decided false ⟨13,0⟩,.decided true ⟨13,0⟩,.decided true ⟨16,0⟩]
  for t in times do
    for p in replies do
      for q in replies do
        for a in [0,190,290,300] do
          for b in [0,99,100,290] do
            for k in List.range 6 do
              let x := {sample 1 a 11 11 with proof := p}
              let y := variant k {sample 2 b 11 11 with proof := q,whenPaid := t}
              let row := [x,y]
              let answers := [12,13,16].map fun day => encode (review ledger105 ⟨day,2⟩ row)
              if answers != [12,13,16].map (fun day => encode (review ledger105 ⟨day,2⟩ row.reverse)) then
                throw (IO.userError "order changed the result")
              IO.println (String.intercalate " " (answers.map toString))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
import sys
from pathlib import Path
cases=product([(11,0),(12,0),(12,1),(12,2)],range(4),range(4),[0,190,290,300],[0,99,100,290],range(6))
rows=Path(sys.argv[1]).read_text().splitlines()
assert len(rows)==6144
def evidence(p,day):
    if p==0 or day<([0,13,13,16][p]):return [False,True]
    return [p!=1]
def check(t,p,q,a,b,k,day):
    if k==4:return 0
    before=[False,True] if t==(12,1) else [t<(12,1)]
    values={a*x+b*(y and early and k==0)>=290
            for x,y,early in product(evidence(p,day),evidence(q,day),before)}
    return 1 if len(values)==2 else 2+int(values.pop())
fixed=invalid=unknown=0
for line,case in zip(rows,cases):
    vals=list(map(int,line.split()))
    assert vals==[check(*case,d) for d in [12,13,16]],(case,vals)
    for u,v in zip(vals,vals[1:]):assert u==1 or u==v
    invalid+=vals[0]==0
    fixed+=vals[0]==1 and vals[2]!=1
    unknown+=vals[2]==1
print('receipt6144',len(rows),'duplicate',invalid,'resolved',fixed,'open',unknown)
PY
