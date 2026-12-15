#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPromiseCutsComplete
open Obligations Obligations.Audit IndependentGuarantee BookPromiseCuts BookDischargeCuts

def testDoc (i mode x paid : Nat) : IO Unit := do
  let kind := match i with
    | 0 => Issuer.bank
    | 1 => Issuer.otherCreditInstitution
    | 2 => Issuer.commercialOrganization
    | _ => Issuer.other
  let d := indexed kind
  let doc := match mode with
    | 0 => d
    | 1 => {d with writing := ⟨.oral,true,some 2⟩}
    | 2 => {d with writing := ⟨.paper,false,some 2⟩}
    | 3 => {d with writing := ⟨.electronic,true,some 3⟩}
    | 4 => {d with quantity := none}
    | 5 => {d with validity := none}
    | 6 => {d with beneficiary := none}
    | 7 => {d with id := 99}
    | 8 => {d with secured := some 3}
    | 9 => {d with principal := some 2}
    | 10 => {d with guarantor := some 0}
    | 11 => {d with subject := .money 8}
    | 12 => {d with quantity := some (.atMost 17 (.observed 9))}
    | 13 => {d with issueDate := none}
    | 14 => {d with callEvent := none}
    | _ => {d with writing := ⟨.electronic,true,some 2⟩}
  let b := BookSuretyCuts.contract true true paid
  let res := compareAmounts doc b.terms (BookWarningCuts.dispute b 1 1 0 20) 7 15 b.ledger unknown x 15
  let out := match res with
    | none => "0 0 0"
    | some (.independent,a,n) => s!"1 {a} {n}"
    | some (.surety,a,n) => s!"2 {a} {n}"
  IO.println s!"{i} {mode} {x} {paid} {out}"

def main : IO Unit := do
  for i in [:4] do
    for mode in [:16] do
      for x in [:32] do
        for paid in [0,1,2,5,10,20,25,30] do
          testDoc i mode x paid
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
counts=[0,0,0]
diff=0
for args in itertools.product(range(4),range(16),range(32),(0,1,2,5,10,20,25,30)):
    i,m,x,paid=args
    n=min(17,x) if m==12 else max(25-x,0)
    want=(0,0,0)
    if i==3 and m not in range(6,12):
        left=20 if m==4 else max(0,n-paid)
        want=(2,min(20,left),min(15,left))
    elif i!=3 and m in (0,12,15):
        want=(1,n,n)
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+want,(args,actual,want)
    counts[want[0]]+=1
    diff+=want[1]!=want[2]
assert next(rows,None) is None
print('promisecuts',sum(counts),*counts,diff)
PY
