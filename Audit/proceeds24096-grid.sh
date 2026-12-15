#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookProceedsDecision
open Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for k in [0,1,300,500,999,1000,1001,1500,2000,3000,4000,1000*2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+k,consent,by omega⟩
      for pay in [0:1004] do
        let cash := if pay == 1002 then k/2 else if pay == 1003 then 2^96 else k+pay
        let verdict := run105 e cash
        let state := match stage e cash with
          | .unchanged => 0
          | .revise => 1
          | .paid => 2
          | .absent => 3
        IO.println s!"{state} {verdict.1} {verdict.2} {successor e cash} {limit e cash}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
from fractions import Fraction
checks=old=new=unpriced=0
for k,consent,pay in product([0,1,300,500,999,1000,1001,1500,2000,3000,4000,1000*2**70],[False,True],range(1004)):
    cash=k//2 if pay==1002 else 2**96 if pay==1003 else k+pay
    proceeds=cash
    to_creditor=min(proceeds,k)
    proceeds-=to_creditor
    remaining=1000-min(proceeds,1000)
    title=min(remaining,600)
    moved=max(0,title-100-150)
    status=3 if remaining==0 else 2 if moved==0 else 1 if moved!=350 else 0
    rate=sum(Fraction(b*3650,365*10000) for b in [2000,1000,k])
    valid=rate.denominator==1
    cap=min(500,max(0,(k if consent else min(k,1000))-to_creditor))
    want=[str(v).lower() for v in [status,valid and moved==350,valid and moved>0,moved,cap]]
    got=next(rows).split()
    assert got==want,(k,consent,cash,got,want)
    old+=got[1]=='true'
    new+=got[2]=='true'
    unpriced+=not valid
    checks+=1
assert next(rows,None) is None and checks==24096 and old<new and unpriced>0
print("proceeds24096",checks,old,new,unpriced)
PY
