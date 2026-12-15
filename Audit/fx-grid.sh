#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFXTests
open Obligations CurrencyClause CurrencyPayment
def main : IO Unit := do
  for x in [:8] do
    for y in [:4] do
      for a in [:5] do
        for b in [:5] do
          for p in [:10] do
            for m in [Rounding.exact,.agreedHalfUp] do
              let z : Balance := ⟨⟨x,y+1,Nat.succ_pos _⟩,3⟩
              let r : Rate := ⟨a+1,b+1,Nat.succ_pos _,Nat.succ_pos _⟩
              match z.credit ⟨.rubles,r,m⟩ ⟨.rubles,p⟩ with
              | .ok q => IO.println s!"{q.outstanding.numerator} {q.outstanding.denominator} {q.excess}"
              | .error .paymentRoundingNeeded => IO.println "?"
              | .error _ => IO.println "unexpected"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from fractions import Fraction
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
count=0
for x,y,a,b,p,rounded in product(range(8),range(1,5),range(1,6),range(1,6),range(10),range(2)):
    nominal,rate=Fraction(x,y),Fraction(a,b)
    amount=nominal*rate
    due=int(amount+Fraction(1,2)) if rounded else amount
    if not rounded and due.denominator!=1 and p>due:
        expected='?'
    else:
        left=0 if p>=due else nominal-p/rate
        expected=f'{left.numerator} {left.denominator} {3+max(0,p-due)}'
    got=next(results)
    assert got==expected,(x,y,a,b,p,rounded,expected,got)
    count+=1
assert next(results,None) is None
print('credit',count)
PY
