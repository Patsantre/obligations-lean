#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBarrierTests
open Obligations.Audit.BookBarrier
def main : IO Unit := do
  for a in [5:16] do
    for b in [a+1:17] do
      for t in [5:20] do
        IO.println ((active a b t).map (fun v => if v then 1 else 0) |>.getD 2)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a in range(5,16):
    for b in range(a+1,17):
        for t in range(5,20):
            assert int(next(results))==int(a<=t<b)
assert not list(results)
print('990 creditor barriers')
PY
