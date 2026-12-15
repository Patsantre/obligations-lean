#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDiagnosisTest
open Obligations.Audit BookBankGap
def main : IO Unit := do
  let deltas : List Int := ((List.range 129).map fun n => Int.ofNat n - 64) ++ [-(Int.ofNat (2^80)),Int.ofNat (2^80)]
  for c in [actual,unresolved,fixedShares] do
    for d in deltas do
      for x in [false,true] do
        for y in [false,true] do
          IO.println (if BookDiagnosis.Bank.test c d x y then 1 else 0)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
# Перебор распределений и остатков, без вызова проверки интервалов Lean.
shares=[{b for b,p in product(range(31),range(51)) if b+p==50},
        {b for b,p in product(range(4),repeat=2) if b+p==3},{2}]
counts=[0,0,0]
total=0
for i,(bank,balances) in enumerate(zip(shares,({0},{3,11},{3,11}))):
    possible={b-v for b,v in product(bank,balances)}
    for d,x,y in product([*range(-64,65),-2**80,2**80],range(2),range(2)):
        expected=int(not x or not y or d in possible)
        got=int(next(rows))
        assert got==expected,(i,d,x,y,got,expected)
        total+=1
        counts[i]+=1-got
assert next(rows,None) is None and total==1572 and counts==[100,123,129],counts
print("diagnosis1572",total,*counts)
PY
