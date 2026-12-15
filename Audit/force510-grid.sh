#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookForceTests
open Obligations.Audit.BookForce
def main : IO Unit := do
  for a in [:4] do
    for b in [:4] do
      for c in [:4] do
        for d in [:4] do
          for t in [:5] do
            for k in [:5] do
              IO.println ((check a b c d 1 3 t k).map (fun v => if v then 1 else 0) |>.getD 2)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,c,d,t,k in product(*([range(4)]*4+[range(5)]*2)):
    assert int(next(results))==(0 if not 1<=t<3 else 1 if all(x<=k for x in [a,b,c,d]) else 2)
assert not list(results)
print('6400 force')
PY
