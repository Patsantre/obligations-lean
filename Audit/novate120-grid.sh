#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimMutualBridge
open Obligations Obligations.Audit BookClaimMutualBridge
def main : IO Unit := do
  for k in [3,7,97,2^70+1] do
    for z in [0,1,k,29*k-1,29*k] do
      for w in [1,k-1,k] do
        for consent in [false,true] do
          let .ok (n,x,y,r) := exampleAt k z w consent | throw (IO.userError s!"{k} {z} {w}")
          IO.println s!"{n} {x} {y} {r}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=0
for k in (3,7,97,2**70+1):
    for z,w,consent in product((0,1,k,29*k-1,29*k),(1,k-1,k),(0,1)):
        got=list(map(int,next(rows).split()))
        assert got==[consent,0,k-w,30*k-z],(k,z,w,consent,got)
        n+=1
assert n==120 and next(rows,None) is None
print('novate120',n)
PY
