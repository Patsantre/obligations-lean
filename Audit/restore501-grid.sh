#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRestoredInterval
open Obligations.Audit.BookRestored
def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for p in [:3] do
        for t in [:13] do
          for x in [:t+1] do
            IO.println ((net a b p x (t-x)).toOption.getD 999)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=0
for a,b,p,t in product(range(7),range(7),range(3),range(13)):
    seen=set()
    for x in range(t+1):
        m=int(next(results))
        assert m==max(0,a-x)+max(0,b-t+x)+p
        seen.add(m)
        n+=1
    assert seen==set(range(max(a+b-t,0)+p,a+b-min(a,b,t)+p+1))
assert not list(results)
print(n,'restorations')
PY
