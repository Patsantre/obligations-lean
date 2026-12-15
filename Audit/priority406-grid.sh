#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPriorityFundTests
open Obligations.Audit.BookPriorityFund
def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for c in [:7] do
        for d in [:7] do
          for n in [:13] do
            IO.println (check [⟨a,b⟩,⟨c,d⟩] n).toNat
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ok=0
for a,b,c,d,n in product(*([range(7)]*4+[range(13)])):
    answer=any(min(k,a)==b and min(n-k,c)==d for k in range(n+1))
    assert int(next(results))==answer
    ok+=answer
assert not list(results)
print('31213 allocations,',ok,'possible')
PY
