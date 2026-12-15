#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookProhibitTests
open Obligations.Audit.BookProhibit
def main : IO Unit := do
  for a in [none,some false,some true] do
    for b in [none,some false,some true] do
      IO.println ((clear a b).map (fun v => if v then 1 else 0) |>.getD 2)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b in product([None,False,True],repeat=2):
    assert int(next(results))==(0 if True in (a,b) else 2 if None in (a,b) else 1)
assert not list(results)
print('9 Prohibit')
PY
