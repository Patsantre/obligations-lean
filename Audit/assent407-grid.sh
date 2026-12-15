#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAssentTests
open Obligations.Audit.BookAssent Obligations.ClaimTransfer
def main : IO Unit := do
  for cash in [false,true] do
    for knows in [false,true] do
      for ed in [Edition.book2016,.sinceJune2018] do
        for n in [:8] do
          for x in [:6] do
            for y in [:6] do
              match read (exampleCase cash knows ed n x y) with
              | .ok (due,b,why,h) =>
                let code := match why with
                  | .passed => 0
                  | .challengeable .former382 => 1
                  | .challengeable .nonmoney388 => 2
                  | _ => 3
                IO.println [due,b.toNat,code,h]
              | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for cash,knows,ed,n,x,y in product(range(2),range(2),range(2),range(8),range(6),range(6)):
    due=max(n-x-y,0)
    assert json.loads(next(results))==[due,int(due>0),1+ed if due and not cash and knows else 0,6]
assert not list(results)
print('2304 cases in two editions')
PY
