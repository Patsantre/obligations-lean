#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookQueueTests
open Obligations PaymentComponents Audit.CourtInterestSettlement Audit.BookQueue
def orders : List Priority :=
  [statutory,⟨.costs,.principal,.useInterest,by decide⟩,⟨.useInterest,.costs,.principal,by decide⟩,
   ⟨.useInterest,.principal,.costs,by decide⟩,firstPrincipal,⟨.principal,.useInterest,.costs,by decide⟩]
def main : IO Unit := do
  for i in [:4] do
    for p in [:4] do
      for d in [:4] do
        let s : AmountsDue := ⟨i,p,d⟩
        for n in [:11] do
          let mut outcomes : List AmountsDue := []
          for a in [:n+1] do
            for b in [:n-a+1] do
              let r := allocate s ⟨a,b,n-a-b⟩
              unless outcomes.contains r do outcomes := r :: outcomes
          IO.println (String.intercalate " " (outcomes.map fun r => s!"{r.interest},{r.penalty},{r.damages}"))
  for o in orders do
    for c in [0,2,30,200] do
      for u in [0,3,20,300] do
        for k in [0,5,500,2100] do
          for n in [0,1,2,3,5,10,150,500,600,1000,2150,3000] do
            let r := (Debt.mk c u k 7).settle n o
            let t := r.remaining
            IO.println s!"{t.costs} {t.useInterest} {t.principal} {t.delayInterest} {r.unapplied}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product, permutations
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
cases=unique=orders=0
for i,p,d,n in product(range(4),range(4),range(4),range(11)):
    due=(i,p,d)
    expected={r for r in product(*(range(v+1) for v in due)) if sum(r)==max(0,sum(due)-n)}
    got={tuple(map(int,v.split(','))) for v in next(results).split()}
    assert got==expected,(due,n,expected,got)
    assert (len(got)==1)==(n==0 or n>=sum(due) or sum(v>0 for v in due)<=1)
    unique+=len(got)==1
    cases+=1
for order,c,u,k,n in product(permutations(range(3)),[0,2,30,200],[0,3,20,300],[0,5,500,2100],[0,1,2,3,5,10,150,500,600,1000,2150,3000]):
    r=[c,u,k,7]
    left=n
    for j in (*order,3):
        part=min(r[j],left)
        r[j]-=part
        left-=part
    got=list(map(int,next(results).split()))
    assert got==r+[left],(order,c,u,k,n,got,r,left)
    orders+=1
assert next(results,None) is None
print('sanctions',cases,'unique',unique,'orders',orders)
PY
