#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookWindowTests
open Obligations.Audit.BookWindow
def main : IO Unit := do
  for a in [0,1,3] do
    for b in [3,5,7] do
      for cap in [1,3,5] do
        for lo in [0,1,2,3,5,7] do
          for hi in [0,2,4,6,8] do
            for m in [Mode.author,.atReceipt,.later] do
              let mut result := #[]
              for r in sums m a b cap lo hi do
                match r with
                | .ok n => result := result.push n
                | .error _ => throw (IO.userError "unexpected")
              IO.println result.toList
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=interior=0
for a,b,c,l,h,m in product([0,1,3],[3,5,7],[1,3,5],[0,1,2,3,5,7],[0,2,4,6,8],range(3)):
    def at(t):
        return c if m==2 else min(c,2*(t>a)+3*(t>b))
    expected={at(t) for t in range(l,h+1)}
    actual=set(json.loads(next(results)))
    assert actual==expected,(a,b,c,l,h,m,actual,expected)
    count+=1
    interior+=bool(expected-{at(l),at(h)})
assert not list(results)
print(count,'windows',interior,'with interior values beyond endpoints')
PY
