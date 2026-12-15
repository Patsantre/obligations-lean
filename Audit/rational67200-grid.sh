#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimRationalFraction
open Obligations.Audit BookClaimRationalNormalize BookClaimSeriesTests
open BookClaimCessionTests (buyer)
open BookUnified (ledger105)
def terms : Nat → BookImpute.Pair
  | 0 => equal
  | 1 => designated
  | 2 => {ordinaryPair with notice := .sent .written .second (some true) .prompt}
  | _ => ordinaryPair
def row (day x i : Nat) (new : Bool) : BookClaimDivision.Row :=
  ⟨{BookPointLinks.sample day x day day with recipient := if new then buyer else ledger105.beneficiary},terms i⟩
def main : IO Unit := do
  for a in [1:8] do
    for x in [0,1,2,5,9,12] do
      for mask in [:4] do
        for i in [:4] do
          for j in [:4] do
            for y in [0,1,3,7,12] do
              for z in [0,1,3,7,12] do
                let us := [row 12 y i (mask%2==1),row 13 z j (mask/2==1)]
                match calculate ⟨8,4⟩ a [row 11 x 0 false] us with
                | some (true,true) => IO.println "all"
                | some (false,false) => IO.println "none"
                | some (true,false) => IO.println "both"
                | _ => throw (IO.userError "unexpected verdict")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from fractions import Fraction
from collections import Counter
from functools import lru_cache
import sys
data=iter(Path(sys.argv[1]).read_text().splitlines())
@lru_cache(None)
def post(first,second,amount,mode):
    if mode==0:
        total=first+second
        if total==0:return first,second
        ratio=max(0,total-amount)/total
        return first*ratio,second*ratio
    if mode==1:return max(0,first-amount),second
    if mode==2:return first,max(0,second-amount)
    return max(0,first-max(0,amount-second)),max(0,second-amount)
def answers(a,x,mask,i,j,y,z):
    statuses=set()
    ints=set()
    for u in range(4*x+1):
        assigned=Fraction(u,6)
        held=8-a-(Fraction(2*x,3)-assigned)
        bought=a-assigned
        second=4-Fraction(x,3)
        if min(held,bought)<0:continue
        for bit,amount,mode in ((1,y,i),(2,z,j)):
            if mask&bit:bought,_=post(bought,Fraction(0),Fraction(amount),mode)
            else:held,second=post(held,second,Fraction(amount),mode)
        closed=held+bought==0
        statuses.add(closed)
        if u%6==0:ints.add(closed)
    assert statuses
    return ('both' if len(statuses)==2 else 'all' if True in statuses else 'none'),True in statuses and True not in ints
counts=Counter()
for row in product(range(1,8),(0,1,2,5,9,12),range(4),range(4),range(4),(0,1,3,7,12),(0,1,3,7,12)):
    ans,miss=answers(*row)
    got=next(data)
    assert ans==got,(row,ans,got)
    counts[ans]+=1
    counts['miss']+=miss
assert next(data,None) is None
print('rational67200',sum(counts[k] for k in ('all','both','none')),*(f'{k}={counts[k]}' for k in ('all','both','none','miss')))
PY
