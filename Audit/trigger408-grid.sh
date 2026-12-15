#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTriggerDateTests
open Obligations.Audit.BookTriggerDate
def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for c in [:7] do
        for d in [:7] do
          for e in [:7] do
            IO.println (! (solutions ⟨a,0⟩ [row b c,row d e]).isEmpty).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ok=0
for a,b,c,d,e in product(range(7),repeat=5):
    answer=any(max(b,a,t)==c and max(d,a,t)==e for t in range(8))
    assert int(next(results))==answer
    ok+=answer
assert not list(results)
print('16807 portfolios,',ok,'feasible')
PY
