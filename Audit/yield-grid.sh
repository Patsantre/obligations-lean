#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookYieldTests
open Obligations Obligations.Audit BookYield
def main : IO Unit := do
  for both in [false,true] do
    for excluded in [false,true] do
      for r in [none,some 0,some 35000,some 36000] do
        for n in [:2002] do
          let s := if n = 0 then none else some (33799+n)
          let f : Facts := ⟨both,excluded,r,s⟩
          match UseInterestConsistency.accrued (assess f).history 1 with
          | .ok q => IO.println q
          | .error .rateMissing => IO.println "?"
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
for both,excluded,r,s in product(range(2),range(2),[None,0,35000,36000],[None,*range(33800,35801)]):
    k=s if s is not None else r
    expected='0' if not both or excluded else '?' if k is None else str(int(Fraction(2100*k,3650000)+Fraction(1,2)))
    got=next(results)
    assert got==expected,(both,excluded,r,s,got,expected)
    count+=1
assert next(results,None) is None
print('interest',count)
PY
