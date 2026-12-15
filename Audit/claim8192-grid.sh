#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimCases
open Obligations.Audit.BookClaimCases Obligations.Audit.BookClaimReview
open Obligations.Audit.BookClaimOpening Obligations.Audit.BookClaimPosting
open Obligations.ClaimTransfer.Statutory (Evidence)
open Obligations.Surety (Moment)

def catalog (n : Nat) : List File := match n with
  | 0 => base.files
  | 1 => [sale,candidate .expenses no "расходы"]
  | 2 => [candidate .reward no "награда",candidate .reward no "награда"]
  | 3 => [candidate .expenses no "награда",candidate .reward no "награда"]
  | 4 => [candidate .reward .pending "награда"]
  | 5 => [candidate .reward no "остаток"]
  | 6 => [candidate .reward yes "награда"]
  | _ => [sale]

def code : Option (Bool × Bool) → Nat
  | none => 4
  | some (a,b) => a.toNat + 2*b.toNat

def main : IO Unit := do
  let dates : List Moment := [⟨12,0⟩,⟨12,1⟩,⟨12,2⟩,⟨10,0⟩]
  let proofs : List Evidence := [.decided true ⟨12,0⟩,.pending,.decided false ⟨12,0⟩,.decided true ⟨17,0⟩]
  let lists := [["остаток"],["награда"],["остаток","награда"],["цена","расходы","остаток"]]
  for n in List.range 8 do
    for left in [0,1] do
      for labels in lists do
        for stamp in dates do
          for evidence in proofs do
            for limits in [[],[primaryLimit],[rewardLimit],[primaryLimit,rewardLimit]] do
              for id in [1,2] do
                let r := {first with labels := if left == 0 then ["остаток"] else ["награда","остаток"]}
                let s : Slip := ⟨{second.transfer with id := id,whenPaid := stamp,proof := evidence},labels⟩
                let b := {base with files := catalog n,transfers := [r,s],limits := limits}
                let x := code (review b)
                if x != code (review {b with transfers := [s,r],files := b.files.reverse}) then
                  throw (IO.userError "list order changed verdict")
                IO.println x
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from collections import Counter
import sys
# R is the carried balance, A the award, P the sale price, E expenses.
def expected(n,left,labels,stamp,evidence,limits,identifier):
    if identifier==1 or n in (3,4,5,6) or stamp==3:return 4
    available=set({0:'RAPE',1:'RPE',2:'RA',7:'RP'}[n])
    results=set()
    for i,j in product(available & set(['R','AR'][left]),available & set(['R','A','RA','PER'][labels])):
        amounts=Counter()
        amounts[i]+=190
        amounts[j]+=100
        if limits in (1,3) and amounts['R']!=290:continue
        if limits in (2,3) and amounts['A']!=100:continue
        for early,confirmed in product([[True],[False,True],[False]][stamp],
                                      [[True],[False,True],[False],[False,True]][evidence]):
            results.add(190*(i=='R')+100*(j=='R' and early and confirmed)>=290)
    return int(False in results)+2*int(True in results)
data=Path(sys.argv[1]).read_text().splitlines()
assert len(data)==8192
for row,c in zip(data,product(range(8),range(2),range(4),range(4),range(4),range(4),[1,2])):
    assert int(row)==expected(*c),(row,c,expected(*c))
counts=Counter(map(int,data))
assert len(counts)==5
print('claim8192',len(data),'invalid',counts[4],'inconsistent',counts[0],'open',counts[3],'negative',counts[1],'positive',counts[2])
PY
