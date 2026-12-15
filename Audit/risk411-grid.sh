#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCessionRiskTests
open Obligations.Audit.BookCessionRisk
def main : IO Unit := do
  for p in [0,1,1000,3000,5500,7000,9999,10000] do
    for d in [19:26] do
      for bad in [false,true] do
        for lim in [none,some 0,some 1,some 4500,some 7000,some 9999,some 10000,some 11000] do
          match result p d bad lim with
          | .ok xs => IO.println xs
          | .error _ => throw (IO.userError s!"unexpected {p} {d} {bad} {lim}")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for p,d,bad,lim in product([0,1,1000,3000,5500,7000,9999,10000],range(19,26),range(2),[None,0,1,4500,7000,9999,10000,11000]):
    due=0 if bad or lim is None or d<=20 else min(10000-p,lim)
    expected=[bad,7000*bad,0,int(bad and lim is not None),due]
    got=json.loads(next(results))
    assert got==expected,(p,d,bad,lim,got,expected)
    count+=1
assert not list(results)
print('risk411',count)
PY
