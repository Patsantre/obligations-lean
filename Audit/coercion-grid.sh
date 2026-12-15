#!/usr/bin/env bash
# From the project root, with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCoercionTests
open Obligations Obligations.Audit.BookCoercion

def main : IO Unit := do
  for done in [:8] do
    let history := if done = 0 then PerformanceHistory.pending else .fulfilled ⟨done,true⟩
    for d in [:9] do
      for e in [:9] do
        for g in [:8] do
          for h in [:8] do
            IO.println ((threshold history 2 [⟨d,g⟩,⟨e,h⟩]).getD 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
count = impossible = 0
for row in product(range(8),range(9),range(9),range(8),range(8)):
    done, d, e, g, h = row
    def charge(day, rate):
        return sum(rate for t in range(3,day+1) if not done or t <= done)
    # Gain is at most 7. A single full period at rate 8 already exceeds it.
    expected = next((r for r in range(1,9) if charge(d,r)>g and charge(e,r)>h),0)
    value = int(next(results))
    if value != expected:
        raise ValueError((row,value,expected))
    count += 1
    impossible += not value
if next(results,None) is not None or count != 41472:
    raise ValueError(count)
print("Проверено наборов",count,"из них без подходящей ставки",impossible)
PY
