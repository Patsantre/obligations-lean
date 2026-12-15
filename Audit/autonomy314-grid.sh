#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAutonomyTests
open Obligations.IndependentGuarantee Obligations.Audit.BookAutonomy
def main : IO Unit := do
  for s in [AssignedSetoff.prohibited,.specified ["a"],.specified ["b"],.anyFromPrincipal] do
    for i in [:4096] do
      let mut pos := []
      let mut neg := []
      for j in [:6] do
        let l := line s (if j < 3 then "a" else "b") (j%3)
        if i / 2^(2*j) % 2 == 1 then pos := l :: pos
        if i / 2^(2*j+1) % 2 == 1 then neg := l :: neg
      IO.println (if check pos neg then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
ok=bad=0
for direct in range(4):
    masks=set()
    for scope,start in product(range(4),range(4)):
        mask=0
        for claim,day in product(range(2),range(3)):
            if (direct & (1<<claim)) or ((scope & (1<<claim)) and start<=day):
                mask |= 1<<(3*claim+day)
        masks.add(mask)
    for i in range(4096):
        yes=sum(((i>>(2*j))&1)<<j for j in range(6))
        no=sum(((i>>(2*j+1))&1)<<j for j in range(6))
        expected=any((m & yes)==yes and not (m & no) for m in masks)
        assert int(next(results))==expected,(direct,i)
        if expected: ok+=1
        else: bad+=1
assert not list(results)
print(ok,"compatible,",bad,"incompatible,",ok+bad,"total")
PY
