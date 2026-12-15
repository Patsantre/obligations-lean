#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTermsTests
open Obligations.Audit.BookTerms Obligations.UnilateralExercise

def main : IO Unit := do
  for a in [false,true] do
    for b in [false,true] do
      for d in [StatutoryRight.none,.mandatory,.dispositive] do
        for c in [false,true] do
          for v in [false,true] do
            for p in [false,true] do
              IO.println (match reported ⟨a,b⟩ ⟨d,c,p,v,0,0⟩ with
                | none => "?"
                | some none => "-"
                | some (some .contract) => "C"
                | some (some .mandatoryLaw) => "M"
                | some (some .dispositiveLaw) => "D")
  for base in [:8] do
    for ask in [:12] do
      for day in [4,5,6] do
        for x in [:7] do
          for y in [:10] do
            let market := if h : 0 < x then some (Market.mk x y h) else none
            IO.println (match raiseAt base ask day market with
              | .outsideExample => "-"
              | .unchanged k => s!"U{k}"
              | .evidenceMissing => "?"
              | .supported k => s!"S{k}"
              | .excess k => s!"E{k}")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
flags = range(2)
count = 0
for a,b,d,c,v,p in product(flags,flags,range(3),flags,flags,flags):
    expected = 'MD'[d-1] if d else '-' if not (c and v) else 'C' if b or p else '-' if a else '?'
    actual = next(results)
    assert actual == expected, (a,b,d,c,v,p,actual,expected)
    count += 1
rent = 0
for base,ask,day,x,y in product(range(8),range(12),range(4,7),range(7),range(10)):
    expected = '-' if ask <= base else f'U{base}' if day < 5 else '?' if not x else ('S' if ask*x <= base*y else 'E')+str(ask)
    actual = next(results)
    assert actual == expected, (base,ask,day,x,y,actual,expected)
    rent += 1
assert next(results,None) is None
print('authority',count,'rent',rent)
PY
