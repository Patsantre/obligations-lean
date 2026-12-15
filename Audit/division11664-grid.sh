#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimSeriesTests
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
          match solve c with
          | some (.error e) => IO.println s!"E {e.row} {reason e.reason}"
          | some (.ok [x,y]) =>
            let endPos := final (opening c) [x,y]
            let v := review ledger105 c.seen (portions c.rows [x,y])
            let answer := if v == some (some true) then 1 else if v == some (some false) then 0 else 2
            IO.println s!"S {x.share.first} {x.share.second} {x.spare} {y.share.first} {y.share.second} {y.spare} {endPos.first} {endPos.second} {answer}"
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
            if left.denominator!=1:return 'E',row,6
            x,y=int(left),used-int(left)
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
    assert line==' '.join(map(str,answer)),(args,line,answer)
    if answer[0]=='E':
        counts['fraction' if answer[2]==6 else 'gap']+=1
    else:
        counts['ok']+=1
        counts['gross']+=sum(args[2:])>=290 and not answer[-1]
        counts['split']+=any(answer[t] and answer[t+1] for t in (1,4))
print('division11664',len(data),*(f'{k} {counts[k]}' for k in ['ok','fraction','gap','gross','split']))
PY
