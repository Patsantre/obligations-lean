#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAssignedTests
open Obligations.Audit.BookAssigned
def main : IO Unit := do
  for a in [:9] do
    for d in [:9] do
      for b in [:9] do
        for m in [false,true] do
          for v in [strict a d b m,amount .inclusive322 a d b m,amount .plenum54 a d b m] do
            match v with
            | .ok n => IO.println n
            | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,d,b,m in product(range(9),range(9),range(9),range(2)):
    assert [int(next(results)) for _ in range(3)]==[int(a<b and (m or d<b)),int(a<=b and (m or max(a,d)<b)),int(a<=b)]
assert not list(results)
print('1458 Assigned')
PY
