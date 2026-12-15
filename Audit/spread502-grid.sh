#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSpreadTests
open Obligations.Audit.BookSpread
def main : IO Unit := do
  for a in [:4] do
    for b in [:4] do
      for c in [:4] do
        for d in [:4] do
          for e in [:4] do
            for f in [:4] do
              IO.println (check [⟨.buy,a,b,c⟩,⟨.sell,d,e,f⟩]).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ok=0
for a,b,c,d,e,f in product(range(4),repeat=6):
    possible=any(max(0,b+s-2*a)==c and max(0,2*d-e-s)==f for s in range(11))
    assert int(next(results))==possible
    ok+=possible
assert not list(results)
print('4096 markets,',ok,'possible')
PY
