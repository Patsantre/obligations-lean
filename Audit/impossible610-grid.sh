#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookImpossibleTests
open Obligations.Audit.BookImpossible
def main : IO Unit := do
  for a in [:3] do
    for b in [:3] do
      for c in [:3] do
        IO.println (Obligations.Audit.BookForgive.code (admit (Obligations.Audit.BookForgive.trit a) (Obligations.Audit.BookForgive.trit b) (Obligations.Audit.BookForgive.trit c)))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for t in product([None,False,True],repeat=3):
    possibilities={a or b or not c for a,b,c in product(*[[False,True] if x is None else [x] for x in t])}
    assert int(next(results))==(1+int(possibilities.pop()) if len(possibilities)==1 else 0), t
assert not list(results)
print('27 Impossible')
PY
