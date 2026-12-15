#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookIndemnifyTests
open Obligations.Audit.BookIndemnify
def main : IO Unit := do
  for f in [false,true] do
    for n in [1:16] do
      for cap in [:16] do
        match calculate f n cap .pending with
        | .ok x => IO.println x
        | .error (.loss "B") => IO.println 99
        | _ => throw (IO.userError "unexpected")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for f,n,c in product(range(2),range(1,16),range(16)):
    amounts={c if f else min(c,n+m) for m in range(17)}
    assert int(next(results))==(amounts.pop() if len(amounts)==1 else 99)
assert not list(results)
print('480 indemnities')
PY
