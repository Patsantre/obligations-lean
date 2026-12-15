#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSetoffProofTests
open Obligations Obligations.Audit.BookSetoffProof
open Obligations.Audit.BookSetoffNotice (day)
open ClaimTransfer.Statutory (Evidence)
def facts : List Evidence :=
  [.pending] ++ [false,true].bind (fun v =>
    [day 19,day 20,⟨20,1⟩,day 22].map (Evidence.decided v))
def observed : Option Bool → String
  | none => "?"
  | some true => "1"
  | some false => "0"
def main : IO Unit := do
  for e in facts do
    for p in facts do
      for r in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
        for t in [day 9,day 10,⟨10,1⟩] do
          for cap in [0,15,55,90] do
            for seen in [day 20,⟨20,1⟩,day 22] do
              let a := caseAt e p r t cap seen
              let v := observed (a.history.notice.active.limitationExpired.atTime a.knownThrough)
              match amount a with
              | .ok (some (n,left)) => IO.println s!"{v} {n} {left}"
              | .error (.history (.factNeeded "offset")) => IO.println s!"{v} gap"
              | _ => IO.println "unexpected"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
facts=[('?',99)]+list(product('01',range(4)))
count=gaps=zero=posted=late=0
for (e,when),p,r,t,cap,seen in product(facts,facts,range(3),range(3),[0,15,55,90],[1,2,3]):
    v=e if when<=seen else '?'
    if not cap or t==0 or (t==1 and r==0) or (e=='1' and when<=1):
        expected=f'{v} 0 75'
        zero+=1
    elif when>1:
        expected=f'{v} gap'
        gaps+=1
        late+=v!='?'
    else:
        n=min(cap,60)
        expected=f'{v} {n} {75-n}'
        posted+=1
    got=next(results).strip()
    assert got==expected,(e,when,p,r,t,cap,seen,expected,got)
    count+=1
assert next(results,None) is None
print('proof605',count,'gap',gaps,'availableLater',late,'zero',zero,'posted',posted)
PY
