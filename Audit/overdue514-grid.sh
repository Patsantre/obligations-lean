#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookOverdueTests
open Obligations.Audit.BookOverdue
def main : IO Unit := do
  for a in [5:16] do
    for b in [a+1:17] do
      match late a b with
      | .ok (some r) => IO.println (if r then 1 else 0)
      | _ => throw (IO.userError "unexpected")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a in range(5,16):
    for b in range(a+1,17):
        assert int(next(results))==int(all(t not in range(a,b) for t in range(7,12))), (a,b)
assert not list(results)
print('66 delay intervals')
PY
