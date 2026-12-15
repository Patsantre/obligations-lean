#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPauseLetters
open Obligations.IndependentGuarantee.GuaranteeResponse Obligations.Audit.BookPause

def main : IO Unit := do
  for term in [:10] do
    for proof in [none,some false,some true] do
      for seen in [none,early,some ⟨13,3⟩] do
        for effect in [none,some false,some true] do
          for day in [13:24] do
            let h := hold term reason seen proof effect
            match permission h ⟨day,2⟩ with
            | .ok (some .justified) => IO.println 1
            | .ok (some .unjustified) => IO.println 0
            | .ok (some .undetermined) => IO.println 2
            | _ => throw (IO.userError "unexpected status")
  for i in [:1728] do
    let mut xs := []
    for k in [:3] do
      let code := i / 12^k % 12
      let who := if code < 6 then "фонд" else "наследник"
      let days := if code%3 == 0 then none else some (5+code%3)
      xs := letter who (k+3) (code%6>=3) days :: xs
    match notified xs with
    | .ok stamps => IO.println (stamps.map fun t => (t.map Obligations.Surety.Moment.withinDay).getD 0)
    | _ => throw (IO.userError "unexpected notice")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for term,proof,when,effect,day in product(range(10),range(3),range(3),range(3),range(13,24)):
    if term==0 or day>13+min(term,7) or proof==1 or when==2 or (term>7 and effect==1):
        expected=0
    elif proof==0 or when==0 or (term>7 and effect==0): expected=2
    else: expected=1
    assert int(next(results))==expected,(term,proof,when,effect,day)
for i in range(1728):
    expected=[]
    for person in (0,1):
        messages=[(3+j,i//12**j%12) for j in range(3) if i//12**j%12//6==person]
        grounds=[t for t,v in messages if v%6>=3]
        term=[t for t,v in messages if v%3==2]
        expected.append(max(min(grounds),min(term)) if grounds and term else 0)
    assert json.loads(next(results))==expected,i
assert not list(results)
print("2970 holds, 1728 message sets OK")
PY
