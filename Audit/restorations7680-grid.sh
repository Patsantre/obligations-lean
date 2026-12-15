#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReconcileLogReject
open Obligations.Audit Obligations.Audit.BookTransferLog Obligations.Audit.BookAuthorArchive
open Obligations.IndependentGuarantee.BeneficiaryLiability
def variant (i w p b e : Nat) : List Back × List Refund :=
  let y := compensation ⟨17,w⟩ p
  let z := refund b
  let r : Refund := (expense.1,{expense.2 with amount := e})
  let xs := [first,second]
  let ys := [y,z,r]
  match i with
  | 1 => (xs.reverse,ys.reverse)
  | 2 => (xs,y::ys)
  | 3 => (xs,ys ++ [y])
  | 4 => (xs,ys ++ [compensation ⟨17,w⟩ (p+1)])
  | 5 => (xs,[(first.1,y.2),z,r])
  | 6 => (xs,(compensation ⟨17,w⟩ 0)::ys)
  | 7 => (xs,ys ++ [compensation ⟨19,4⟩ 1])
  | 8 => (xs,[y,z,(r.1,{r.2 with atTime := ⟨14,3⟩})])
  | 9 => (xs,[y,z,(r.1,{r.2 with head := .expense "иной"})])
  | 10 => (xs,[y,z,(r.1,{r.2 with victim := .guarantor})])
  | 11 => (xs,[y,z,(y.1,r.2)])
  | 12 => (xs,ys ++ [r])
  | 13 => ((y.1,zeroBack.2)::xs,ys)
  | 14 => (xs,[compensation ⟨14,0⟩ p,z,r])
  | 15 => (xs,[compensation ⟨17,w⟩ (p-1),z,r,("доп",{y.2 with amount := 1})])
  | 16 => (xs,[y,refund (b/2),r,("доп",{z.2 with amount := b-b/2})])
  | 17 => (xs,ys ++ [compensation ⟨16,3⟩ p])
  | 18 => (xs,ys ++ [(first.1,{y.2 with atTime := ⟨19,4⟩})])
  | 19 => (xs,(r.1,{r.2 with amount := 0,atTime := ⟨13,1⟩})::ys)
  | _ => (xs,ys)

def main : IO Unit := do
  let cut := BookBankGap.actual.cut
  for date in [false,true] do
    for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
      for w in List.range 3 do
        for p in [24,25,26,35] do
          for b in [0,12,15,16] do
            for e in [4,8] do
              for i in List.range 20 do
                let (xs,ys) := variant i w p b e
                let log := merge xs ys
                let accepted := check mode date 15 (fee mode) log known 7 (.attributable .unjustifiedDemand)
                  (15-b) (35-p+(7-e)) [([],0),(atCut,cap date)]
                let doc := {BookRecoup.claim true p with restored := ys}
                let raw := match assess (BookBank.file BookUnified.ledger105 true) (account xs) doc cut with
                  | .ok a => s!"{a.bankBalance} {a.principalBalance} {a.bankCapitalCeiling.getD 999}"
                  | .error _ => "error"
                let entries := match restorationRows ys cut with
                  | .error _ => "conflict"
                  | .ok out =>
                    let early := restoredBy out .principal .capital ⟨17,0⟩
                    let later := restoredBy out .principal .capital cut
                    let bank := restoredBy out .guarantor .capital cut
                    let cost := restoredBy out .principal (.expense "кредит") cut
                    s!"{reusedReceipt out xs cut} {early} {later} {bank} {cost}"
                IO.println s!"{inspect log} {accepted} {raw} |{entries}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
passed=duplicates=reused=checked=0
def flag(b): return str(b).lower()
for date,mode,w,p,b,e,i in product(range(2),range(2),range(3),[24,25,26,35],[0,12,15,16],[4,8],range(20)):
    checked+=1
    unique=i not in (4,11,17)
    valid=unique and i not in (5,8,9,10,14)
    ok=valid and b<=15 and e<=7 and (w>0 or p<=25)
    answer=f"{15-b} {35-p+7-e} {30-b}" if ok else "error"
    early=p if w==0 or i==14 else 0
    cost=0 if i in (9,10) else e
    entries=f"{flag(i==5)} {early} {p} {b} {cost}" if unique else "conflict"
    actual=next(rows).strip()
    expected=f"{flag(valid)} {flag(ok)} {answer} |{entries}"
    assert actual==expected,(date,mode,w,p,b,e,i,actual,expected)
    passed+=ok
    duplicates+=not unique
    reused+=i==5
assert next(rows,None) is None and checked==7680
print("restorations7680",checked,passed,duplicates,reused)
PY
