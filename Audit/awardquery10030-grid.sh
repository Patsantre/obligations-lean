#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAwardQuery
open Obligations.Audit BookEarlySale
def main : IO Unit := do
  for rise in [0,500,1000,3000,1000*2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+rise,consent,by omega⟩
      for i in [0:1003] do
        let cash := if i == 1001 then rise/2 else if i == 1002 then 2^96 else rise+i
        let tags := [Stage.unchanged,Stage.revise,Stage.paid,Stage.absent]
        let results := tags.map (queryAward e cash)
        IO.println (String.join (results.map fun p => if p.2 then "2" else if p.1 then "1" else "0"))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
totals=[0,0,0]
for rise,consent,i in product([0,500,1000,3000,1000*2**70],[False,True],range(1003)):
    cash=rise//2 if i==1001 else 2**96 if i==1002 else rise+i
    valid=Fraction((3000+rise)*3650,365*10000).denominator==1
    remaining=max(0,1000-max(0,cash-rise))
    cases=set()
    if valid:
        for award in range(151):
            due=max(0,min(600,remaining)-100-award)
            cases.add(3 if remaining==0 else 2 if due==0 else 0 if due==350 else 1)
    want=''.join('0' if t not in cases else '2' if len(cases)==1 else '1' for t in range(4))
    got=next(rows)
    assert got==want,(rise,consent,cash,got,want)
    totals[len(cases)]+=1
assert next(rows,None) is None and min(totals)>0 and sum(totals)==10030
print('awardquery10030',*totals)
PY
