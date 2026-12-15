#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookMixedRiskTests
open Obligations.Audit.BookMixedRisk
def main : IO Unit := do
  for business in [false,true] do
    for careful in [false,true] do
      for why in [shared,omitted,.increasedLoss yes yes,.sharedBreach no yes yes] do
        for base in [1:9] do
          for left in [:10] do
            for paid in [:10] do
              IO.println (run business careful why base left paid)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for business,careful,why,base,left,paid in product(range(2),range(2),range(4),range(1,9),range(10),range(10)):
    if not business and careful: expected=[0,0,0,0]
    elif left>base or (why==0 and left==base) or (why==3 and left!=base): expected=[1]
    else: expected=[0,base-left,max(left-paid,0),int(left>paid)]
    got=json.loads(next(results))
    assert got==expected,(business,careful,why,base,left,paid,got,expected)
    count+=1
assert not list(results)
print('mixed513',count)
PY
