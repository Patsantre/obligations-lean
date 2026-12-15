#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookExpenseLinkHistory
open Obligations.Audit Obligations.Audit.BookExpenseLink Obligations.Audit.BookAuthorArchive
open Obligations.IndependentGuarantee.BeneficiaryLiability
def negative :=
  (assess (BookBank.file BookUnified.ledger105 true) {recourse with permissions := []}
    (evidence (some ⟨15,35,0⟩) 7 (.attributable .unjustifiedDemand)) BookBankGap.actual.cut).map
    fun a => (a.bankBalance,a.principalBalance)
def causes : List Causation :=
  [.attributable .unjustifiedDemand,.unrelated,.unresolved,.attributable (.unreliableAnnex 0 0),.attributable .unjustifiedDemand]
def main : IO Unit := do
  unless (match negative with | .error .reimbursement => true | _ => false) do throw (IO.userError "control 1")
  unless (match evaluate none 7 (.attributable .unjustifiedDemand) with | .error .attribution => true | _ => false) do throw (IO.userError "control 2")
  unless (match evaluate (some ⟨15,35,0⟩) 7 (.attributable .unjustifiedDemand) with | .ok (⟨15,35,0⟩,some 30,15,42) => true | _ => false) do throw (IO.userError "control 3")
  for date in [false,true] do
    for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
      for k in List.range 33 do
        let d := (k : Int) - 1
        for rows in [[],[BookUnified.firstRecord],[BookUnified.firstRecord,⟨415,31⟩]] do
          for i in List.range 5 do
            let c := (causes[i]?).getD .unrelated
            for x in [0,7] do
              let b := d.toNat
              let p := (50-d).toNat + (if i = 0 then x else 0)
              let res := BookExpenseLink.check mode date d (fee mode) [([],0),(atCut,cap date)] rows x c b p
              let raw := match evaluate (some (BookExpenseLink.split d)) x c with
                | .ok (_,some ceiling,u,v) => s!"{ceiling} {u} {v}"
                | .error .lossCause => "cause"
                | .error .attribution => "shares"
                | _ => "unexpected"
              IO.println s!"{res} {raw}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
counts=[0]*3
for date,mode,d,rows,i,x in product(range(2),range(2),range(-1,32),range(3),range(5),[0,7]):
    b,p= d,50-d
    points=[(0,0),(420,p),(450,50)]+[(410,25),(415,31)][:rows]
    pts=sorted(points)
    valid=all(0<=v-u<=m-n for (n,u),(m,v) in zip(pts,pts[1:]))
    if not 0<=b<=30: raw='shares'
    elif i==2 and x>0: raw='cause'
    else: raw=f'30 {b} {p+(x if i in (0,4) else 0)}'
    ok=valid and raw==f'30 {b} {p+(x if i==0 else 0)}'
    value=next(results).strip()
    assert value==str(ok).lower()+' '+raw,(date,mode,d,rows,i,x,value,raw,ok)
    counts[rows]+=ok
assert next(results,None) is None
print('funding3960 3960',*counts)
PY
