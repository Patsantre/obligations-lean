#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookWindupTests
open Obligations.Audit.BookWindup
def main : IO Unit := do
  for k in [Obligations.Liquidation.RegistryKind.windingUp,.reorganization,.liquidation,.inactiveExclusion] do
    for a in [:3] do
      for b in [:3] do
        match readEntry k (Obligations.Audit.BookForgive.trit a) (Obligations.Audit.BookForgive.trit b) with
        | .ok x => IO.println (if x then 1 else 0)
        | .error .specialRule => IO.println 2
        | .error (.evidence "q") => IO.println 3
        | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for k,a,b in product(range(4),range(3),range(3)):
    assert int(next(results))==(0 if k<2 or a==1 else 3 if a==0 else 1 if k==2 else [3,2,1][b])
assert not list(results)
print('36 Windup')
PY
