#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookStaffTests
open Obligations.Audit.BookStaff
def main : IO Unit := do
  let vs := [none,some false,some true]
  for a in vs do
    for b in vs do
      for c in vs do
        for law in vs do
          for defect in vs do
            IO.println (run .employee a b c law defect)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,c,l,d in product([None,False,True],repeat=5):
    assert int(next(results))==(0 if False in (a,b,c) else 4 if None in (a,b,c) else 10)
assert not list(results)
print('243 employees')
PY
