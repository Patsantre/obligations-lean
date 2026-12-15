#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFilingIntersection
open Obligations.Audit.BookFilingIdentity
open Obligations.Audit.BookFilingUnits
open Obligations.Audit.BookFilingIntersection
open Obligations.Audit.BookAfterCut (early late)
open Obligations.Surety.Deadline (Band)
def parts : List Band :=
  [0,50,250,400].bind fun i => [0,100,200,300].map fun w => ⟨1400+i,1400+i+w⟩

def main : IO Unit := do
  for t in [early,late] do
    for x in parts do
      for y in parts do
        for z in parts do
          for same in [false,true] do
            let c := if same then
              { record t [] with filings := [action x,{action y with filedOn := 7},action z] }
              else record t [x,y,z]
            let s := short c
            let d := detailed c c.filings
            if decide (x = y) then
              let lower := min s.collectible d.confirmed
              let upper := min s.collectible (d.confirmed+d.undecided)
              for goal in [0,125,500] do
                unless guide goal c s == max lower (min goal upper) do
                  throw (IO.userError "Неверное уточнение суммы")
            IO.println s!"{s.collectible} {s.lower} {s.upper} {s.concurrent} {d.confirmed} {d.undecided}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
import sys
rows=open(sys.argv[1]).read().splitlines()
parts=[range(i,i+w) for i,w in product([0,50,250,400],[0,100,200,300])]
cases=product([0,400],parts,parts,parts,[False,True])
assert len(rows)==16384,len(rows)
sets={}
gaps=losses=0
for row,(paid,x,y,z,concurrent) in zip(rows,cases):
    cap=min(500,700-paid)
    unpaid=set(range(paid,700))
    prior=[x,z] if concurrent else [x,y,z]
    firm=set().union(*prior)&unpaid
    upper=(firm|set(y))&unpaid
    key=(cap,max(0,max(map(len,prior))-paid),sum(map(len,prior)),len(y) if concurrent else 0)
    expected=key+(len(firm),len(upper)-len(firm))
    assert tuple(map(int,row.split()))==expected,(row,expected,paid,x,y,z,concurrent)
    a,b=min(cap,len(firm)),min(cap,len(upper))
    assert min(cap,key[1])<=a<=b<=min(cap,key[2]+key[3])
    gaps+=int(a<b)
    if not concurrent:
        assert a==b
        sets.setdefault(key,set()).add(a)
        losses+=int(a!=min(cap,key[2]))
collisions=sum(len(s)>1 for s in sets.values())
assert gaps and collisions and losses
print('identity16384',len(rows),'prior_keys',len(sets),'collisions',collisions,
      'upper_overstates',losses,'concurrent_gaps',gaps)
PY
