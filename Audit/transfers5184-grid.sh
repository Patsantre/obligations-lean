#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTransferLogConflict
open Obligations.Audit Obligations.Audit.BookTransferLog Obligations.Audit.BookAuthorArchive
open Obligations.IndependentGuarantee.BeneficiaryLiability
def variant (i w p b : Nat) : List Back × List Refund :=
  let y := compensation ⟨17,w⟩ p
  let z := refund b
  let xs := [first,second]
  let ys := [y,z,expense]
  match i with
  | 1 => (xs.reverse,ys.reverse)
  | 2 => (second::xs,y::ys)
  | 3 => (xs,(compensation ⟨17,w⟩ (p+1))::ys)
  | 4 => (xs,(first.1,y.2)::ys)
  | 5 => (zeroBack::xs,ys)
  | 6 => (xs,(compensation ⟨17,w⟩ 0)::ys)
  | 7 => ((first.1,{first.2 with atTime := ⟨19,4⟩})::xs,(compensation ⟨19,4⟩ 100)::ys)
  | 8 => (xs,("расход",⟨.principal,.expense "кредит",⟨14,3⟩,1⟩)::ys)
  | _ => (xs,ys)
def main : IO Unit := do
  for date in [false,true] do
    for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
      for d in [(10:Nat),15,25] do
        for w in List.range 3 do
          for p in [24,25,26,35] do
            for b in [0,15,16,25] do
              for i in List.range 9 do
                let (xs,ys) := variant i w p b
                let allRows := merge xs ys
                let ok := check mode date d (fee mode) allRows known 7 (.attributable .unjustifiedDemand)
                  (d-b) (50-d-p+3) [([],0),(atCut,cap date)]
                let doc := {BookRecoup.claim true p with
                  allocation := fun s _ => if s.principal = 420 then some ⟨d,50-d,0⟩
                    else if s.principal = 410 then some ⟨25,25,0⟩ else none
                  restored := ys}
                let raw := match assess (BookBank.file BookUnified.ledger105 true) (account xs) doc BookBankGap.actual.cut with
                  | .ok a => s!"{a.bankBalance} {a.principalBalance}"
                  | .error _ => "error"
                let early := state allRows ⟨17,0⟩
                let atPay := state allRows ⟨17,1⟩
                let curve := BookBeneficiary.check (observations allRows known d)
                IO.println s!"{inspect allRows} {ok} {early.reimbursed} {early.principal} {atPay.reimbursed} {atPay.principal} {raw} {curve}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
accepted=lost=bad=0
for date,mode,d,w,p,b,i in product(range(2),range(2),[10,15,25],range(3),[24,25,26,35],[0,15,16,25],range(9)):
    visible=i not in (3,4,5,8)
    local=visible and b<=d and p<=50-d and (w>=1 or p<=25)
    possible=local and 0<=50-d-25<=10
    got=next(results).strip().split()
    assert got[:2]==[str(visible).lower(),str(possible).lower()],(d,w,p,b,i,got)
    if visible:
        assert list(map(int,got[2:6]))==[410,p if w==0 else 0,420,p if w<=1 else 0]
        assert got[-1]==str(15<=d<=25).lower()
        if local and not possible:
            assert d==10 and 25+int(got[4])-int(got[2])<50-d and got[-1]=="false"
    expected=[str(d-b),str(50-d-p+3)] if local else ['error']
    assert got[6:-1]==expected,(d,w,p,b,i,got,expected)
    accepted+=possible
    lost+=local and not possible
    bad+=not visible
assert next(results,None) is None
print('transfers5184 5184',accepted,lost,bad)
PY
