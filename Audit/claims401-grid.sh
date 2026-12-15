#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPointClaimsTerms
open Obligations.Audit.BookPointClaims
def main : IO Unit := do
  for p in [false,true] do
    for n in [1,8000,8999,9000,9001,10000] do
      for d in [6,7,8,20] do
        let result := match checkRight p n d with
          | .ok (.awaitingTransfer,[]) => 0
          | .ok (.reviewed,[.absent]) => 1
          | .ok (.reviewed,[.insufficient]) => 2
          | .ok (.reviewed,[]) => 3
          | _ => 99
        IO.println result
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for p,n,d in product([False,True],[1,8000,8999,9000,9001,10000],[6,7,8,20]):
    expected=0 if d<7 else 1 if not p else 2 if n>9000 else 3
    assert int(next(results))==expected,(p,n,d)
assert not list(results)
print('claims401',48)
PY
