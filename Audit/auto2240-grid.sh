#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPayersControl
open Obligations.Audit Obligations.Audit.BookPayers Obligations.Audit.BookTransferLog
open Obligations.Audit.BookAuthorArchive Obligations.IndependentGuarantee.Variation
def batch (a b s j : Nat) : List (Reimbursement String) :=
  let e : Reimbursement String := ⟨⟨15,1⟩,.principal,none,a⟩
  let l : Reimbursement String := ⟨⟨17,1⟩,.principal,none,b⟩
  let r : Reimbursement String := ⟨⟨16,1⟩,.surety,none,s⟩
  match j with
  | 1 => [l,r,e]
  | 2 => [{e with amount := a/2},l,r,{e with amount := a-a/2}]
  | 3 => [{e with amount := a-1},l,r,{e with amount := 1,payer := .surety}]
  | 4 => [e,r,{l with atTime := ⟨17,2⟩}]
  | 5 => [e,r,l,⟨⟨18,1⟩,.principal,some "д",5⟩]
  | 6 => [e,{r with atTime := ⟨19,4⟩},l]
  | _ => [e,r,l]
def main : IO Unit := do
  for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
    for date in [false,true] do
      for a in [409,410,411,415,420] do
        for b in [9,10,11,16] do
          for s in [0,20,25,30] do
            for j in List.range 7 do
              let cs := batch a b s j
              let raw := match creditedCapital lines.reverse cs with
                | .ok n => toString n
                | .error .repaymentAllocation => "x"
                | _ => "other"
              let zs := chosen cs [first,second] []
              let early := seen zs ⟨15,1⟩
              let late := seen zs ⟨17,1⟩
              IO.println s!"{raw} {early} {late} {auto mode date cs} {full mode date lines cs} {full mode date altered cs}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
tested=accepted=refused=0
for mode,date,a,b,s,j in product(range(2),range(2),[409,410,411,415,420],[9,10,11,16],[0,20,25,30],range(7)):
    total=a+b+s+(5 if j==5 else 0)
    raw=total<=450
    early=min(a-(j==3),410)
    late=early if j==4 else min(early+b,420)
    ok=raw and early==410 and late==420 and j!=6
    expect=[str(total) if raw else "x",str(early),str(late),str(ok).lower(),str(ok).lower(),"false"]
    got=next(rows).split()
    assert got==expect,((mode,date,a,b,s,j),got,expect)
    tested+=1
    accepted+=ok
    refused+=raw and not ok
assert next(rows,None) is None and tested==2240
print('auto2240',tested,accepted,refused)
PY
