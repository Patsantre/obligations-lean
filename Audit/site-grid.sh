#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSiteTests
open Obligations Obligations.Audit.BookSite Obligations.PlaceOfPerformance
def main : IO Unit := do
  for same in [0,1,50,100,500,2150] do
    for other in [0,10,49,50,51,1000,2149,2150,3000] do
      for day in [:9] do
        for r in [Audit.WireConsistency.Reading.sarbash,.plenum54] do
          for i in [PaymentAllocation.Side.first,.second] do
            let b := {book same other with reading := r}
            let d := safeBalance b day i
            let state := match d with
              | none => "?"
              | some x => s!"{x.costs} {x.useInterest} {x.principal} {x.delayInterest}"
            IO.println s!"{lower b day i} {upper b day i} {state}"
  for carrier in [none,some 2] do
    for business in [false,true] do
      for known in [false,true] do
        for special in [none,some (Source.contract,4)] do
          let d : Obligation Nat Nat := ⟨0,1,.perform 0⟩
          IO.println (initialPlace d id (kind ⟨carrier,business,3,known⟩) special)
  for n in [:11] do
    for k in [:11] do
      for day in [:10] do
        let moves := [{there with extra := n},{back with extra := k}]
        IO.println s!"{location 1 day moves} {charge .debtor day moves} {charge .creditor day moves} {total day moves}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
rows = sites = moves = 0
for same,other,day,r,i in product([0,1,50,100,500,2150],[0,10,49,50,51,1000,2149,2150,3000],range(9),range(2),range(2)):
    known = other*(day>=6)
    if i: amounts = [0]
    elif r: amounts = [known+same*(day>=5)]
    else: amounts = [known,known+same]
    states=set()
    for paid in amounts:
        rem=[]
        for part in ([0,0,100,0] if i else [30,20,2100,0]):
            used = min(part,paid)
            paid -= used
            rem.append(str(part-used))
        states.add(' '.join(rem))
    result=states.pop() if len(states)==1 else '?'
    expected=f"{min(amounts)} {max(amounts)} {result}"
    actual=next(results)
    assert actual==expected,(same,other,day,r,i,actual,expected)
    rows+=1
for carrier,business,known,special in product(range(2),repeat=4):
    expected=4 if special else 2 if carrier else 3 if business and known else 0
    assert int(next(results))==expected
    sites+=1
for n,k,d in product(range(11),range(11),range(10)):
    debtor,creditor=k*(d>=6),n*(d>=3)
    expected=[2 if 3<=d<6 else 1,debtor,creditor,debtor+creditor]
    assert list(map(int,next(results).split()))==expected
    moves+=1
assert next(results,None) is None
print('balances',rows,'goods',sites,'changes',moves)
PY
