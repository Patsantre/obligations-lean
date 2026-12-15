#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDirectionLogCases
open Obligations.Audit Obligations.Audit.BookDirectionLog Obligations.Audit.ReturnCapacity
open Obligations.Audit.ReturnRegister Obligations.IndependentGuarantee.Variation

def facts : List BookImpute.Pair :=
  let a := BookImpute.binary 1 2 false false
  [a,BookImpute.binary 1 2 true false,BookImpute.binary 1 1 false false,
   {a with notice := .sent .written .first (some true) .before},
   {a with notice := .sent .oral .second (some true) .prompt},
   {a with notice := .sent .conduct .second (some true) .late},
   {a with notice := .sent .written .second (some false) .during},
   {a with notice := .sent .written .second none .during},
   {a with notice := .sent .written .second (some true) .unclear},
   {a with special := .contested}]
def showResult : Except Gap (List (Posting Nat)) → String
  | .ok [p] => s!"{p.share 0},{p.share 1}"
  | .error .account => "account"
  | .error (.intention .receipt) => "receipt"
  | .error (.intention .promptness) => "prompt"
  | .error (.intention .conflictingRules) => "rules"
  | .error (.units .fractionalUnit) => "fraction"
  | .error (.units .exceedsTotal) => "total"
  | .error (.units .exceedsDesignatedDebt) => "only"
  | _ => "unexpected"
def main : IO Unit := do
  for a in [1,2,4] do
    for b in [1,2,4] do
      let ls : List (RecoveryLine Nat) := [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩]
      for n in [1,2,3,5] do
        let r : Row Nat := ⟨⟨3,0⟩,.principal,none,n⟩
        for m in [0,1,2,4] do
          for t in [2,3,4] do
            let cs := [r,⟨⟨t,0⟩,.principal,some 1,m⟩]
            for rd in [Reading.current,.reserve] do
              for f in facts do
                let xs := [Instruction.mk r 0 1 f]
                IO.println (showResult (replay ls cs rd [] xs) ++ " " ++ showResult (solve ls cs rd xs))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
from collections import Counter
def expect(a,b,n,m,t,rd,i):
    y=max(0,b-m) if rd or t<=3 else b
    if i>=7:return ['receipt','prompt','rules'][i-7]
    if n>a+y:return 'total'
    if i==2:
        if n*a%(a+y):return 'fraction'
        x=n*a//(a+y)
    elif i in (3,4):
        x=n if i==3 else 0
        if x>a or n-x>y:return 'only'
    elif i==1:x=max(0,n-y)
    else:x=min(n,a)
    return f'{x},{n-x}'
rows=iter(open(sys.argv[1]))
count=Counter()
for z in product([1,2,4],[1,2,4],[1,2,3,5],[0,1,2,4],[2,3,4],range(2),range(10)):
    a,b,n,m,t,rd,i=z
    raw=expect(*z)
    result='account' if ',' in raw and m+int(raw.split(',')[1])>b else raw
    got=next(rows).split()
    assert got==[raw,result],(z,got,raw,result)
    count['ok' if ',' in result else result]+=1
assert next(rows,None) is None and sum(count.values())==8640
print('directions8640 8640',dict(count))
PY
