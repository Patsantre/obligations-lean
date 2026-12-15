#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDeriveTests
open Obligations Obligations.Audit.BookDerive ChoiceOfPerformance
def main : IO Unit := do
  for p in [:16] do
    for s in [:16] do
      for m in [:4] do
        IO.println (testStandards p s m)
  for d in [:7] do
    for n in [:8] do
      for mask in [:32] do
        for x in [:2] do
          for y in [:2] do
            IO.println (testOffer d n mask x y)
  for h in [Holder.debtor,.creditor,.thirdParty] do
    for i in [Initiative.choiceBy .debtor,.choiceBy .creditor,.choiceBy .thirdParty,.creditorDemands,.debtorPerforms] do
      for s in [ChoiceStage.awaitingChoice,.deadlineMissed,.fixed 0,.fixed 1] do
        for n in [:3] do
          IO.println (testChoice h i s n)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

count=0
def check(expected,case):
    global count
    got=int(next(results))
    assert expected==got,(case,expected,got)
    count+=1
for p,s,m in product(range(16),range(16),range(4)):
    chosen=[((p>>k)&3) or ((s>>k)&3) for k in (0,2)]
    check(2 if any(x & ~m for x in chosen) else 1 if all(chosen) else 3,(p,s,m))
for d,n,mask,x,y in product(range(7),range(8),range(32),range(2),range(2)):
    check(1 if x or y or not 0<n<d else 3 if mask else 2,(d,n,mask,x,y))
for h,i,s,n in product(range(3),range(5),range(4),range(3)):
    actor=h if s==0 else 3 if h==0 else 4
    check(s if s>=2 else n+2 if n<2 and actor==i else 1,(h,i,s,n))
assert next(results,None) is None
print("derive105",count)
PY
