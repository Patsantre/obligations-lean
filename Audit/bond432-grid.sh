#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBondJoint
open Obligations Obligations.Audit BookBond BookExit
def amount (o : Option (Obligation String Nat)) : String :=
  match o with
  | none => "-"
  | some ⟨x,y,.perform n⟩ => s!"{x}/{y}/{n}"
  | some _ => "bad"
def main : IO Unit := do
  for n in [0,1,3,9] do
    let a : Account String := ⟨⟨"другая","ремонт","Д","К"⟩,13,n+2,1,by decide,by omega⟩
    let b := secured a "П" "Н"
    for cap in [none,some 0,some 1,some 2,some 5,some 12] do
      for stop in [15,17,20] do
        let paper := {b with surety := {b.surety with totalPaymentLimit := cap,activeOn := fun day => decide (day < stop)}}
        for day in [0,1,2,3,4,6] do
          match paper.atTime (t a day) with
          | .error _ => IO.println "error"
          | .ok o => IO.println s!"{o.owner} {o.principalBalance} {o.coveredDue} {amount o.againstIssuer} {amount o.againstSurety}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=held=sold=empty=0
for face,cap,stop,day in product([2,3,5,11],[None,0,1,2,5,12],[15,17,20],[0,1,2,3,4,6]):
    who='К' if day<2 else 'П' if day<4 else 'Н'
    covered=min(face,cap if cap is not None else face) if day>0 and 13+day<stop else 0
    issuer=f'Д/{who}/{face}' if day>0 else '-'
    provider=f'П/{who}/{covered}' if who!='П' and covered>0 else '-'
    expected=f'{who} {face} {covered} {issuer} {provider}'
    out=next(results).strip()
    assert expected==out,(face,cap,stop,day,out,expected)
    n+=1
    held+=int(who=='П' and covered>0)
    sold+=int(who=='Н' and covered>0)
    empty+=int(issuer==provider=='-')
assert next(results,None) is None
print('bond432',n,'held',held,'sold',sold,'empty',empty)
PY
