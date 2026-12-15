#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPortionTests
open Obligations.Audit.BookPortion
def main : IO Unit := do
  for a in [:10] do
    for b in [:10] do
      for c in [:10] do
        for d in [:10] do
          IO.println (check [⟨a,b⟩,⟨c,d⟩]).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from fractions import Fraction
ok=0
for a,b,c,d in product(range(10),repeat=4):
    ratios={Fraction(n,m) for m,n in [(a,b),(c,d)] if m}
    valid=b<=a and d<=c and len(ratios)<=1
    assert int(next(results))==valid
    ok+=valid
assert not list(results)
print('10000 pairs,',ok,'possible fractions')
PY
