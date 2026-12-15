#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookOffsetTests
open Obligations.Audit.BookOffset
def main : IO Unit := do
  for a in [:13] do
    for b in [:13] do
      for c in [:13] do
        IO.println (posting a b c).units
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,c in product(range(13),repeat=3):
    assert int(next(results))==len(list(zip(range(a),range(b),range(c))))
assert not list(results)
print('2197 Offset')
PY
