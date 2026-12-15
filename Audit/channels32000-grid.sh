#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimChannelsTests
open Obligations.Audit BookClaimChannels BookClaimSeriesTests
open BookClaimCessionTests (buyer)
open BookUnified (ledger105)
def values := [0,1,9,30,39,100,260,290,351,390]
def facts : Nat → BookImpute.Pair
  | 0 => equal
  | 1 => designated
  | 2 => {ordinaryPair with notice := .sent .written .second (some true) .prompt}
  | _ => ordinaryPair
def row (day x mode : Nat) (b : Bool) : BookClaimDivision.Row :=
  ⟨{BookPointLinks.sample day x day day with recipient := if b then buyer else ledger105.beneficiary},facts mode⟩
def main : IO Unit := do
  for p in [1,39,145,260,289] do
    for b in [:4] do
      for i in [:4] do
        for j in [:4] do
          for x in values do
            for y in values do
              let s := BookClaimChannelsAccount.state 290 p 100
              let rs := [row 11 x i (b%2==1),row 12 y j (b/2==1)]
              match run s rs with
              | .error e => IO.println s!"E {e.row}"
              | .ok ls =>
                let t := finish s rs ls
                IO.println s!"S {t.held.first} {t.held.second} {t.acquired} {(BookClaimJournal.sums ls).spare}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
from fractions import Fraction
from collections import Counter
data=iter(Path(sys.argv[1]).read_text().splitlines())
values=[0,1,9,30,39,100,260,290,351,390]
def expected(p,b,i,j,x,y):
    balances=[[290-p,100],[p,0]]
    spare=0
    for idx,(mode,amount) in enumerate(((i,x),(j,y))):
        who=b>>idx&1
        a,c=balances[who]
        if mode==0:
            used=min(amount,a+c)
            first=Fraction(used*a,a+c) if a+c else 0
            if first%1:return f"E {idx}"
            part,other=int(first),used-int(first)
        elif mode==1:part,other=min(a,amount),0
        elif mode==2:part,other=0,min(c,amount)
        else:
            other=min(c,amount)
            part=min(a,amount-other)
        balances[who]=[a-part,c-other]
        spare+=amount-part-other
    (a,c),(r,t)=balances
    assert t==0 and a+c+r+x+y-spare==390
    return f"S {a} {c} {r} {spare}"
counts=Counter()
for row in product((1,39,145,260,289),range(4),range(4),range(4),values,values):
    wanted=expected(*row)
    got=next(data)
    assert got==wanted,(row,wanted,got)
    counts[got[0]]+=1
    if got.startswith("S ") and int(got.split()[-1])>0 and sum(map(int,got.split()[1:4]))>0:counts['both']+=1
assert next(data,None) is None
print("channels32000",counts['S']+counts['E'],"success",counts['S'],"fraction",counts['E'],"spareWithDebt",counts['both'])
PY
