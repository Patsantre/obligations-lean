#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCitationExample
open Obligations Obligations.Audit BookIndemnity BookApportion BookCitation
def reason : Option Problem → String
  | none => "ok"
  | some .missingReceipt => "missing"
  | some .missingLoss => "loss"
  | some .otherPool => "pool"
  | some .otherPeriod => "period"
def result : Verdict → String
  | .unresolvedLink => "link"
  | .baseRejected => "base"
  | .conflict => "conflict"
  | .accepted => "accepted"
def main : IO Unit := do
  let past := [[],[extra],[{extra with term := .exactly 49}],[firstMin 0]]
  let a := firstMin 60
  let b := secondMin 60
  let now := [[],[a],[b],[a,b],[a,secondMin 50],[a,a],[wrong],[extra],
    [{b with receipt := "Z"}],[{b with pool := "иная"}],
    [{a with term := .maximum 10}],[{a with term := .exceptAmount 60}]]
  let options := [[],[firstMin 110],[secondMin 100],[{b with term := .exactly 50}],
    [{a with loss := "II",term := .maximum 79}],[wrong,extra]]
  for d in [14,20,25] do
    for ps in past do
      for ns in now do
        for add in options do
          let all := ns ++ add
          let err := unresolved schedule archive current ps ++ unresolved schedule current archive all
          IO.println s!"{result (runCase d ps all)} {err.length}"
  for flip in [false,true] do
    for k in ["A","B","C","Z"] do
      for p in ["цена","иная"] do
        for j in ["I","II","III"] do
          let x : Direction := ⟨"x",p,k,j,.exactly 0⟩
          IO.println (reason (if flip then issue schedule archive current x else issue schedule current archive x))
  for (ps,ns) in [([extra],[a,a,b]),([],[a,b]),([],[a,{b with source := "D1"}]),
      ([{extra with term := .exactly 49}],[a]),([],[a,secondMin 50]),([],[wrong]),
      ([],[a,b,{a with source := "D5",term := .exactly 120}]),
      ([extra],[{a with source := "D3"},b])] do
    match extract ps ns with
    | none => IO.println "-"
    | some ss => IO.println (String.intercalate "," ss)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from collections import Counter
tally=Counter()
for d,p,r,z in product([14,20,25],range(4),range(12),range(6)):
    missing=int(p==3)+int(r in [6,7,8,9])+2*int(z==5)
    def passes(n):
        m=110-n
        return p!=2 and [True,n>=60,m>=60,n>=60 and m>=60,n>=60 and m>=50,n>=60,False,False,False,False,n<=10,n!=60][r] and [True,n>=110,m>=100,m==50,140-n<=79,False][z]
    expected='link' if missing else 'base' if d<15 else 'accepted' if any(passes(n) for n in range(10,111)) else 'conflict'
    out=next(results).strip()
    assert out==f'{expected} {missing}',(d,p,r,z,expected,missing,out)
    tally[expected]+=1
for flip,k,p,j in product([False,True],'ABCZ',['цена','иная'],['I','II','III']):
    expected='missing' if k=='Z' else 'period' if (k=='C')!=flip else 'pool' if p!='цена' else 'loss' if j=='III' else 'ok'
    assert next(results).strip()==expected,(flip,k,p,j)
for expected in ['D1,D2','D1,D2','D1','D3','-','-','D5','D3,D2']:
    got=next(results).strip()
    assert got==expected,(expected,got)
assert next(results,None) is None
print('citation864',sum(tally.values()),dict(tally),'links',48,'cores',8)
PY
