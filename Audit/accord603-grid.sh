#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAccordTests
open Obligations.Audit.BookAccord
def main : IO Unit := do
  for x in [:20] do
    for y in [:20] do
      for r in [false,true] do
        IO.println ((finish x y r).getD 99)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for x,y,r in product(range(20),range(20),range(2)):
    assert int(next(results))==next(t for t in range(20) if t>=x and (not r or t>=y))
assert not list(results)
print('800 Accord')
PY
