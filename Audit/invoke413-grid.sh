#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookInvokeTests
open Obligations.Audit.BookInvoke
def main : IO Unit := do
  for a in [:10] do
    for b in [:10] do
      for n in [:11] do
        for p in [6,7] do
          match test a p b n with
          | .ok r => IO.println [r.principalLeft,r.counterLeft]
          | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,n,p in product(range(10),range(10),range(11),[6,7]):
    used=min(a,b,n) if p==7 else 0
    assert json.loads(next(results))==[a-used,b-used]
assert not list(results)
print('2200 counterclaims')
PY
