#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDirectionLogCases
open Obligations.Audit Obligations.Audit.BookDirectionLog Obligations.Audit.ReturnCapacity
open Obligations.Audit.ReturnRegister Obligations.IndependentGuarantee.Variation

def main : IO Unit := do
  for n in [409,410,411,420] do
    for m in [9,10,11,41] do
      for slot in [0,1,2] do
        for rd in [Reading.current,.reserve] do
          for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
            for date in [false,true] do
              IO.println (trial n m ⟨17,slot⟩ rd mode date)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
ok=0
for z in product([409,410,411,420],[9,10,11,41],range(3),range(2),range(2),range(2)):
    n,m,t,*_=z
    expected=n==410 and 10<=m<=40 and t>=1
    got=next(rows).strip()
    assert got==str(expected).lower(),(z,got,expected)
    ok+=expected
assert next(rows,None) is None and ok==32
print('bankdirection384 384',ok,'accepted')
PY
