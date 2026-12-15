#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLivingTests
open Obligations MaintenanceIndexation Audit.BookLiving
def main : IO Unit := do
  for old in [:6] do
    for now in [:7] do
      for base in [:8] do
        for prior in [0,3,8] do
          for term in [none,some 1,some 5,some 10] do
            for r in [CurrencyClause.Rounding.exact,.agreedHalfUp] do
              let m := standard ⟨old+1,Nat.succ_pos _⟩ ⟨now+1,Nat.succ_pos _⟩ prior
              match installmentAmount .otherDirectSupport base m term r with
              | .ok q => IO.println q
              | .error .roundingNeeded => IO.println "?"
              | .error _ => IO.println "unexpected"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from fractions import Fraction
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
count=0
for old,now,base,prior,term,r in product(range(1,7),range(1,8),range(8),[0,3,8],[0,1,5,10],range(2)):
    raw=max(Fraction(base*now,old),base,prior,term)
    expected=str(int(raw+Fraction(1,2))) if r else '?' if raw.denominator!=1 else str(raw)
    got=next(results)
    assert got==expected,(old,now,base,prior,term,r,got,expected)
    count+=1
assert next(results,None) is None
print('maintenance',count)
PY
