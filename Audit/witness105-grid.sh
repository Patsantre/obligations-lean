#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookWitnessTests
open Obligations.Audit
def main : IO Unit := do
  for i in [:901] do
    let d := (i : Int) - 450
    IO.println (BookBankGap.passes BookBankGap.actual d)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

allowed={outstanding for outstanding,returned in product(range(31),range(421))
         if outstanding+returned==50}
count=0
for delta in range(-450,451):
    actual=json.loads(next(results))
    assert actual is (delta in allowed),(delta,actual)
    count+=1
assert next(results,None) is None
print("witness105",count,len(allowed))
PY
