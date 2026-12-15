#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimPartialTests
open Obligations.Audit BookClaimPartial BookClaimPartialLots BookClaimCession
open BookClaimCessionTests (buyer)
open BookUnified (ledger105)
def values := [0,1,2,4,8]
def row (i x : Nat) (b : Bool) :=
  {BookPointLinks.sample i x (10+i) (10+i) with recipient := if b then buyer else ledger105.beneficiary}
def main : IO Unit := do
  for p in [1:8] do
    for day in [11,12,13,14] do
      let n := BookLetters.msg (deal buyer) day true
      for b in [:8] do
        for x in values do
          for y in values do
            for w in values do
              let rs := [row 1 x (b%2==1),row 2 y (b/2%2==1),row 3 w (b/4==1)]
              let lo := lower rs p 8
              let hi := upper buyer n rs p
              if rs.all (supported buyer n) && BookPointLinks.paid direct rs <= p && lo <= hi then
                IO.println s!"{lo} {hi}"
              else IO.println "-"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
from collections import Counter
data=iter(Path(sys.argv[1]).read_text().splitlines())
values=[0,1,2,4,8]
counts=Counter()
for p,day,b,x,y,w in product(range(1,8),range(11,15),range(8),values,values,values):
    states={(8-p,p,0)}
    for i,v in enumerate((x,y,w)):
        new=set()
        for old,assigned,due in states:
            if b & (1<<i):
                if day<=11+i and v<=assigned:new.add((old,assigned-v,due))
            else:
                for z in range(v+1 if day>11+i else 1):
                    if z<=assigned and v-z<=old:new.add((old-(v-z),assigned-z,due+z))
        states=new
    possible={s[2] for s in states}
    line=next(data)
    found=set() if line=='-' else set(range(int(line.split()[0]),1+int(line.split()[1])))
    assert found==possible,(p,day,b,x,y,w,line,states)
    assert all(old+assigned+x+y+w==8 for old,assigned,_ in states)
    counts[min(2,len(found))]+=1
assert next(data,None) is None
print("partclaim28000",sum(counts.values()),"unique",counts[1],"multiple",counts[2],"excluded",counts[0])
PY
