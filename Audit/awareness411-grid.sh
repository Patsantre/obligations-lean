#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAwarenessTests
open Obligations.Audit.BookAwareness
def main : IO Unit := do
  let rows := (List.range 4).bind fun i => ((List.range 4).filter (· >= i)).map (fun j => row (i+1) (j+1))
  for x in rows do
    for y in rows do
      for z in rows do
        IO.println (check [x,y] [z]).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
rows=[(i,j) for i in range(1,5) for j in range(i,5)]
tables=set()
for flags in product(range(2),repeat=len(rows)):
    facts=[r for r,f in zip(rows,flags) if f]
    tables.add(tuple(any(a<=i and b<=j for a,b in facts) for i,j in rows))
ok=0
for i,j,k in product(range(len(rows)),repeat=3):
    answer=any(t[i] and t[j] and not t[k] for t in tables)
    assert int(next(results))==answer
    ok+=answer
assert not list(results)
print('1024 records, 1000 queries,',ok,'possible')
PY
