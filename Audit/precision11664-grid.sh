#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimPrecision
open Obligations.Audit.BookClaimScale Obligations.Audit.BookClaimPrecision
open Obligations.Audit.BookClaimSeriesTests Obligations.Audit.BookClaimPortions
open Obligations.Audit.BookClaimDivision Obligations.Audit.BookClaimJournal
open Obligations.Audit.BookImpute Obligations.Audit.BookPointLinks
open Obligations.Audit.BookUnified (ledger105)

def pair : Nat → Pair
  | 0 => designated
  | 1 => {ordinaryPair with notice := .sent .written .second (some true) .prompt}
  | 2 => ordinaryPair
  | 3 => binary 13 11 false true
  | 4 => equal
  | 5 => {ordinaryPair with secured := fun _ => none}
  | 6 => {ordinaryPair with notice := .sent .conduct .first (some true) .unclear}
  | 7 => {ordinaryPair with notice := .sent .written .first (some true) .late}
  | 8 => {ordinaryPair with notice := .sent .written .first none .before}
  | 9 => {ordinaryPair with special := .agreement (.firstThen .first)}
  | 10 => {equal with timing := none}
  | _ => {ordinaryPair with special := .contested}

def reason : Problem → Nat
  | .priority .receipt => 1
  | .priority .promptness => 2
  | .priority .security => 3
  | .priority .timing => 4
  | .priority .conflictingRules => 5
  | .amount .fractionalUnit => 6
  | _ => 7

def values := [0,1,39,100,190,290,351,390,410]
def main : IO Unit := do
  for i in List.range 12 do
    for j in List.range 12 do
      for n in values do
        for m in values do
          let c := two n m (pair i) (pair j)
          let a := opening c
          let k := unit c
          match run (scale k a) (c.rows.map (magnify k)) with
          | .error e => IO.println s!"E {e.row} {reason e.reason}"
          | .ok [x,y] =>
            let endPos := final (scale k a) [x,y]
            IO.println s!"S {k} {x.share.first} {x.share.second} {x.spare} {y.share.first} {y.share.second} {y.spare} {endPos.first} {endPos.second}"
          | _ => throw (IO.userError "invalid input or length")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from fractions import Fraction
from collections import Counter
import sys
def calc(i,j,n,m):
    a,b=290,100
    result=[]
    for row,(policy,amount) in enumerate(((i,n),(j,m))):
        if policy in (5,6,8,10,11):
            return 'E',row,{5:3,6:2,8:1,10:4,11:5}[policy]
        if policy==4:
            used=min(amount,a+b)
            left=Fraction(used*a,a+b) if a+b else Fraction(0)
            x,y=left,used-left
        elif policy in (0,3,9):
            x=min(a,amount)
            y=0 if policy==0 else min(b,amount-x)
        else:
            y=min(b,amount)
            x=0 if policy==1 else min(a,amount-y)
        a-=x
        b-=y
        result.extend([x,y,amount-x-y])
    assert a+b+n+m==390+result[2]+result[5]
    return 'S',*result,a,b,int(a==0)

data=Path(sys.argv[1]).read_text().splitlines()
assert len(data)==11664
counts=Counter()
values=[0,1,39,100,190,290,351,390,410]
for line,args in zip(data,product(range(12),range(12),values,values)):
    answer=calc(*args)
    vals=line.split()
    if answer[0]=='E':
        assert line==' '.join(map(str,answer)),(args,line,answer)
        counts['gap']+=1
        continue
    assert vals[0]=='S' and int(vals[1])>0
    exact=tuple(Fraction(int(x),int(vals[1])) for x in vals[2:])
    assert exact==answer[1:-1],(args,exact,answer)
    counts['ok']+=1
    if any(x.denominator!=1 for x in exact):counts['fraction']+=1
    if exact[-2]==0:counts['closed']+=1
assert (counts['ok'],counts['gap'],counts['fraction'])==(3969,7695,369)
print('precision11664',len(data),'ok',counts['ok'],'fraction',counts['fraction'],'gap',counts['gap'],'closed',counts['closed'])
PY
