#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookInheritanceTests
open Obligations.Audit.BookInheritance
def main : IO Unit := do
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        for d in [:5] do
          for i in [:4] do
            for j in [:4] do
              IO.println (search [⟨a,i,3,b⟩,⟨c,j,3,d⟩]).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ok=0
for a,b,c,d,i,j in product(range(5),range(5),range(5),range(5),range(4),range(4)):
    answer=any(min(a,cap-u)==b and min(c,cap-v)==d for cap in range(10) for u in range(i,4) for v in range(max(j,u),min(cap,3)+1))
    assert int(next(results))==answer
    ok+=answer
assert not list(results)
print('10000 chronological pairs,',ok,'possible')
PY
