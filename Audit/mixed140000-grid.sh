#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimMixedTests
open Obligations.Audit BookClaimMixedRun BookClaimMixed BookClaimChannels
open BookClaimCessionTests (buyer)
open BookUnified (ledger105)
open BookClaimJournal (sums)
def values := [0,1,3,6,12]
def row (i x : Nat) (new : Bool) : BookClaimDivision.Row :=
  ⟨{BookPointLinks.sample i x i i with recipient := if new then buyer else ledger105.beneficiary},
    BookClaimSeriesTests.equal⟩
def main : IO Unit := do
  for p in [1:8] do
    for day in [11,12,13,14] do
      let n := BookLetters.msg (BookClaimCession.deal buyer) day true
      for mask in [:8] do
        for x in values do
          for y in values do
            for w in values do
              let rs := [row 11 x (mask%2==1),row 12 y (mask/2%2==1),row 13 w (mask/4==1)]
              for z in BookClaimMixedJoint.choices p do
                match solve buyer n ⟨8,4⟩ p rs z with
                | .error .address => IO.println "A"
                | .error .allocation => IO.println "Z"
                | .error (.prior e) => IO.println s!"P {e.row}"
                | .error (.later e) => IO.println s!"L {e.row}"
                | .ok m =>
                  let t := finish (cut ⟨8,4⟩ p z m.xs) m.us m.ys
                  let spare := (sums m.xs).spare + (sums m.ys).spare
                  IO.println s!"S {t.held.first} {t.held.second} {t.acquired} {spare}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from fractions import Fraction
from collections import Counter
import sys
data=iter(Path(sys.argv[1]).read_text().splitlines())
def distribute(a,b,x):
    applied=min(a+b,x)
    first=Fraction(a*applied,a+b) if a+b else 0
    if first%1:raise ArithmeticError
    return int(first),applied-int(first),x-applied
def check(p,day,mask,amounts,z):
    cut=day-11
    if mask%(2**cut):return 'A'
    possible={(8-p,4,p,0,0)}
    for i,x in enumerate(amounts[:cut]):
        nxt=set()
        for a,b,c,s,r in possible:
            try:first,second,free=distribute(a+c,b,x)
            except ArithmeticError:return f'P {i}'
            for h in range(first+1):
                if first-h<=a and h<=c:
                    nxt.add((a-(first-h),b-second,c-h,s+free,r+h))
        possible=nxt
    states=[state for state in possible if state[-1]==z]
    if not states:return 'Z'
    assert len(states)==1
    a,b,c,s,r=states[0]
    for i,x in enumerate(amounts[cut:]):
        if mask>>(i+cut)&1:
            applied=min(c,x)
            c-=applied
            s+=x-applied
        else:
            try:first,second,free=distribute(a,b,x)
            except ArithmeticError:return f'L {i}'
            a-=first
            b-=second
            s+=free
    assert a+b+c+sum(amounts)-s==12
    return f'S {a} {b} {c} {s}'
values=[0,1,3,6,12]
counts=Counter()
amb=0
for p,d,m,x,y,w in product(range(1,8),range(11,15),range(8),values,values,values):
    answers=set()
    for z in range(p,-1,-1):
        expected=check(p,d,m,(x,y,w),z)
        actual=next(data)
        assert expected==actual,(p,d,m,x,y,w,z,expected,actual)
        counts[actual[0]]+=1
        if actual.startswith('S '):
            _,a,b,c,s=actual.split()
            answers.add(int(a)+int(c)==0)
    amb+=len(answers)==2
assert next(data,None) is None
print('mixed140000',sum(counts.values()),*(f'{k}={counts[k]}' for k in 'SAZPL'),'ambiguous',amb)
PY
