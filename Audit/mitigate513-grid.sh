#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookMitigateTests
open Obligations.Audit.BookMitigate
def main : IO Unit := do
  for m in [false,true] do
    for n in [:10] do
      for p in [:10] do
        for l in [:10] do
          for v in [netResult m n p l,checked m n p l] do
            match v with
            | .ok x => IO.println x
            | .error (.conflictingEntry 4) => IO.println 99
            | _ => throw (IO.userError "unexpected")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for m,n,p,l in product(range(2),range(10),range(10),range(10)):
    r=n-l if l<=n and (not m or not n+p or l<n+p) else 99
    assert int(next(results))==(r if n+p else 0)
    assert int(next(results))==r
assert not list(results)
print('2000 deductions, 2 variants')
PY
