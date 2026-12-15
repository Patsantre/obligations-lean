#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSubrogCutsComplete
open Obligations Obligations.Audit BookSubrogCuts

def main : IO Unit := do
  for g in [0,3,7] do
    for q in [0,2,5] do
      for y in [0,2,6] do
        for b in [0,3,8] do
          for sale in [0,4,7] do
            for cash in [0,2,6] do
              for n in [0,1,3,7] do
                for cap in [0,2,6] do
                  for a in [0,1,2,6] do
                    let r : Report Nat := ⟨2,b,sale,cash,n,⟨3,cap+1,1⟩,a⟩
                    if window r g q y 0 g then
                      IO.println s!"{low r g q} {high r g q y} {window r g q y 1 3}"
                    else IO.println "-"

  for posted in [0,2,4,6] do
    for date in [0,14,15] do
      let rs : List RecipientPayment.AmountOnDay := if date = 0 then [] else [⟨date,1⟩]
      let b := BookSuretyCuts.contract true true posted
      let c := BookPenaltyCuts.claim []
      let incident := BookPenaltyCuts.delay BookSynallagma.sale BookExchangeCuts.full BookDepositCuts.reversed 1 c
      for y in [14,15,16,18] do
        let valid := BookPenaltyCuts.test c 1 incident && BookSuretyCuts.accepts b 1 1 0 15 20 c y
        for cash in [0,2,5] do
          for n in [0,1,3] do
            for a in [0,6,9,10] do
              for start in [0,5,9,11] do
                let r := {statement with offeredCash := cash, toSurety := n, inherited := a}
                IO.println (valid && scan b 1 1 0 20 c rs r y start (start+2))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools,functools
@functools.lru_cache(None)
def possible(senior,junior,sale,cash):
    if not sale and not cash:return {junior}
    out=set()
    if cash:out.update(possible(max(0,senior-1),junior,sale,cash-1))
    if sale:out.update(possible(max(0,senior-1),junior if senior else max(0,junior-1),sale-1,cash))
    return out
rows=iter(open(sys.argv[1]))
count=ok=multiple=positive=0
for args in itertools.product((0,3,7),(0,2,5),(0,2,6),(0,3,8),(0,4,7),(0,2,6),(0,1,3,7),(0,2,6),(0,1,2,6)):
    g,q,y,b,sale,cash,n,cap,a=args
    outcomes=set()
    for u in range(y+1):
        for v in range(3):
            if u+v!=min(y+2,b):continue
            for p in range(min(g,y-u)+1):
                for left in possible(g-p,q+p,sale,cash):
                    if q+p-left==n and min(left,cap)==a:outcomes.add(p)
    line=next(rows).strip()
    actual=set()
    if line!='-':
        l,h,w=line.split()
        actual=set(range(int(l),int(h)+1))
        assert (w=='true')==bool(outcomes & {1,2,3}),(args,outcomes,line)
    assert outcomes==actual,(args,outcomes,line)
    ok+=bool(outcomes)
    multiple+=len(outcomes)>1
    positive+=bool(outcomes) and 0 not in outcomes
    count+=1
assert count==34992 and multiple>0 and positive>0 
total=valid=0
for args in itertools.product((0,2,4,6),(0,14,15),(14,15,16,18),(0,2,5),(0,1,3),(0,6,9,10),(0,5,9,11)):
    posted,date,y,cash,n,a,start=args
    hit=False
    for award in range(1,6):
        if posted>award or date==14 or (date==15 and posted==0):continue
        q=posted-int(date!=0)
        g=20+award-posted+max(0,3-award)
        if g-min(g,19)+min(g,14)!=y:continue
        for u in range(y+1):
            if not 0<=10-u<=4:continue
            for p in range(start,min(start+2,y-u)+1):
                hit|=any(q+p-left==n and min(left,10)==a for left in possible(g-p,q+p,12,cash))
    lean=next(rows).strip()
    assert lean==str(hit).lower(),(args,lean,hit)
    total+=1
    valid+=hit
assert total==6912 and valid>0 and next(rows,None) is None
print('subrogcuts',count,ok,multiple,positive,total,valid)
PY
