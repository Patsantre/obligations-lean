#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimTwoTests
open Obligations.Audit BookClaimJournal BookClaimRecipients BookClaimCession
open BookClaimCessionTests (buyer)
open BookClaimSeriesTests (two equal)
open BookUnified (ledger105)
def values := [0,1,38,39,40,78,195,290,351,389,390,410]
def main : IO Unit := do
  for i in [10,11,12,13] do
    for j in [10,11,12,13] do
      for x in values do
        for y in values do
          let c := two x y equal equal
          let n := BookLetters.msg (deal buyer) i true
          let m := BookClaimTwoTests.delivery j
          let f : Payee := fun t => (address buyer n t).getD "?"
          let rs := c.rows.map (route f)
          if rs.all (fun r => address2 c buyer m r.money.whenPaid == some r.money.recipient) then
            match run (BookClaimPortions.opening c) rs with
            | .error e => IO.println s!"E {e.row}"
            | .ok ls =>
              let a := BookRemit.bound .all (fun _ => 0) (lots (portions rs ls))
              let b := BookRemit.bound .all (fun _ => 0) (lots (BookClaimTwoFunds.others rs ls))
              let r := final (BookClaimPortions.opening c) ls
              IO.println s!"S {a} {b} {r.first} {r.second} {(sums ls).spare}"
          else IO.println "D"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
from collections import Counter
data=iter(Path(sys.argv[1]).read_text().splitlines())
def expected(i,j,x,y):
    if any((i<=t)!=(j<=t) for t in [11,12]):return "D"
    a=b=spare=0
    debt=390
    for t,n in enumerate((x,y),11):
        used=min(n,debt)
        if used%39:return f"E {t-11}"
        if i>t:
            a+=used//39*29
            b+=used//39*10
        debt-=used
        spare+=n-used
    return f"S {a} {b} {debt//39*29} {debt//39*10} {spare}"
values=[0,1,38,39,40,78,195,290,351,389,390,410]
counts=Counter()
for row in product(range(10,14),range(10,14),values,values):
    actual=next(data)
    wanted=expected(*row)
    assert actual==wanted,(row,actual,wanted)
    counts[actual[0]]+=1
assert next(data,None) is None
print("holders2304",sum(counts.values()),"accepted",counts["S"],"different",counts["D"],"fraction",counts["E"])
PY
