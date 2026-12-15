#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSettledDecision
open Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for sold in [true,false] do
    IO.println (String.join (ParagraphReview.paragraphs.map fun p =>
      if BookSettled.applies sold p then "1" else "0"))
  for k in [0,1,300,500,999,1000,1001,1500,2000,3000,4000,1000*2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+k,consent,by omega⟩
      for pay in [0:1004] do
        let cash := if pay == 1002 then k/2 else if pay == 1003 then 2^96 else k+pay
        let code := match verdict105 e cash with
          | some .unchanged => 0
          | some .revise => 1
          | some .paid => 2
          | some .absent => 3
          | none => 4
        IO.println code
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
from fractions import Fraction
for sold in (True,False):
    omitted=set(range(72,76)) if sold else set(range(61,76))-{66}
    assert next(rows)==''.join('0' if i in omitted else '1' for i in range(1,106))
counts=[0]*5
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
    result=int(next(rows))
    assert result==(status if valid else 4),(k,consent,pay,status,valid,result)
    counts[result]+=1
assert next(rows,None) is None and sum(counts)==24096 and min(counts)>0
print('settled24096',*counts)
PY
