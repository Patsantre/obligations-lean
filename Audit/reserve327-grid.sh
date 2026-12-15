#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReserveTests
open Obligations.SecurityPayment Obligations.Audit.BookReserve
def main : IO Unit := do
  for h in [:13] do
    for r in [:13] do
      for d in [:13] do
        let f := ({} : Fund).receive h
        for k in [:d+1] do
          let a := split f r d k
          IO.println [a.used,a.toReturn,a.held]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ambiguous=0
for h,r,d in product(range(13),repeat=3):
    seen=set()
    for k in range(d+1):
        pool=list(range(h))
        first,pool=pool[:k],pool[k:]
        give,pool=pool[:r],pool[r:]
        last,pool=pool[:d-k],pool[d-k:]
        used=len(first+last)
        assert json.loads(next(results))==[used,len(give),len(pool)]
        seen.add(used)
    assert seen==set(range(min(max(h-r,0),d),min(h,d)+1))
    ambiguous+=len(seen)>1
assert not list(results)
print('2197 triples, 15379 schedules,',ambiguous,'ambiguous')
PY
