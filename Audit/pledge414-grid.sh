#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPledgedTests
open Obligations.Audit.BookPledged Obligations.DebtAssumption
def main : IO Unit := do
  for cl in [Clause.release,.ordinary] do
    for yes in [false,true] do
      for d in [:7] do
        for l in [:7] do
          for v in [:8] do
            for s in [:6] do
              IO.println ((proceeds cl yes d l v s).toOption.getD 99)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for keep,agree,d,l,v,s in product(range(2),range(2),range(7),range(7),range(8),range(6)):
    amount=min(d,l,max(v-s,0)) if keep or agree else 0
    assert int(next(results))==amount
assert not list(results)
print('9408 pledge cases')
PY
