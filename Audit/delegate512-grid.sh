#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDelegateTests
open Obligations.Audit.BookDelegate
def main : IO Unit := do
  for e in [Obligations.ThirdPartyPayment.Circumstance.absent,.existsButNotKnowable,.creditorKnewOrShouldKnow] do
    for law in [none,some false,some true] do
      for defect in [none,some false,some true] do
        IO.println (address e law defect)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for e,l,d in product(range(3),[None,False,True],[None,False,True]):
    assert int(next(results))==([4,0,30][[None,False,True].index(d)] if not e else [5,10,30][[None,False,True].index(l)])
assert not list(results)
print('27 third parties')
PY
