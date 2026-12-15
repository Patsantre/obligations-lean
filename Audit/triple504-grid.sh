#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTripleTests
open Obligations.Audit.BookTriple Obligations.Audit.CourtInterestSettlement
def main : IO Unit := do
  let rows := (List.range 3).bind fun i => (List.range 3).bind fun p =>
    (List.range 3).map fun d => AmountsDue.mk i p d
  for d in rows do
    for p in rows do
      for q in rows do
        let r := allocate (allocate d p) q
        IO.println [r.interest,r.penalty,r.damages]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
rows=list(product(range(3),repeat=3))
for d,p,q in product(rows,repeat=3):
    left=[max(0,a-b-c) for a,b,c in zip(d,p,q)]
    extra=sum(left)-max(0,sum(d)-sum(p)-sum(q))
    for j in [2,1,0]:
        use=min(left[j],extra)
        left[j]-=use
        extra-=use
    assert json.loads(next(results))==left
assert not list(results)
print('19683 double postings')
PY
