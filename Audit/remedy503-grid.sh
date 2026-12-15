#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRemedyTests
open Obligations.Audit.BookRemedy Obligations.Penalty
def main : IO Unit := do
  let models := [DamagesRule.offset,.exclusive,.cumulative,.choosePenalty,.chooseLoss].bind fun r =>
    (List.range 4).bind fun p => (List.range 4).map fun d => Model.mk r p d
  for x in models do
    for y in models do
      IO.println (probe x y).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
def signature(r,p,d):
    a=0 if r==4 else p
    b=[max(d-p,0),0,d,0,d][r]
    return [(max(a-x-(max(y-b,0) if r==0 else 0),0),max(b-y-(max(x-a,0) if r==0 else 0),0)) for x,y in product(range(8),repeat=2)]
s=[signature(*m) for m in product(range(5),range(4),range(4))]
for a,b in product(s,repeat=2): assert int(next(results))==(a==b)
assert not list(results)
print('6400 model pairs, 64 payment pairs each')
PY
