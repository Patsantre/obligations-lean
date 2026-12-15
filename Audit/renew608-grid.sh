#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRenewTests
open Obligations.Audit.BookRenew
def main : IO Unit := do
  for x in [:15] do
    for y in [:23] do
      for k in [false,true] do
        for o in [false,true] do
          match consent x y k o with
          | .ok v => IO.println (if v then 1 else 0)
          | .error (.factNeeded "p") => IO.println 2
          | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for x,y,k,o in product(range(15),range(23),range(2),range(2)):
    assert int(next(results))==(0 if not k else 1 if o else 0 if x>10 else 2 if y>20 else 1)
assert not list(results)
print('1380 Renew')
PY
