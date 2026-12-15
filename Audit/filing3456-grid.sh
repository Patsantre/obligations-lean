#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDiagnosisPositiveTests
open Obligations.Audit BookDiagnosis.Positive BookFill.ChargeTests
def main : IO Unit := do
  let xs : List (Option Nat) := none :: [0,11,12,16,39,40,2^70].map some
  let ds : List (Option Int) := none :: ([-1,0,30,31,17] : List Int).map some
  for m in [Variant.registered,.waiting,.minimum] do
    for x in xs do
      for d in ds do
        for ys in [[],[suit],[later]] do
          for n in [0,1,399,400,450,499,500,501] do
            IO.println (if screen m x d ys n then 1 else 0)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
bank={None}|{b for b,p in product(range(31),range(51)) if b+p==50}
results=[{0},{500-j for j in range(101)},{500}]
counts=[0,0,0]
total=0
for i,offsets in enumerate(({16},set(range(12,40)),{None})):
    for x,d,k,n in product([None,0,11,12,16,39,40,2**70],[None,-1,0,30,31,17],
                            range(3),[0,1,399,400,450,499,500,501]):
        expected=int(x in offsets and d in bank and n in results[k])
        got=int(next(rows))
        assert got==expected,(i,x,d,k,n,got,expected)
        total+=1
        counts[i]+=got
assert next(rows,None) is None and total==3456 and counts==[24,72,24],counts
print("filing3456",total,*counts)
PY
