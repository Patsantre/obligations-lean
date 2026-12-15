#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookMortalTests
open Obligations.Audit.BookMortal
def main : IO Unit := do
  for s in [false,true] do
    for w in [10,20,30] do
      for a in [:3] do
        for b in [:3] do
          match fate (if s then .creditor else .debtor) w (Obligations.Audit.BookForgive.trit a) (Obligations.Audit.BookForgive.trit b) with
          | .ok .original => IO.println 1
          | .ok .personallyEnded => IO.println 2
          | .ok .passes => IO.println 3
          | .error (.factNeeded "d") => IO.println 0
          | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for s,w,a,b in product([10,20],[10,20,30],range(3),range(3)):
    assert int(next(results))==(1 if s!=w else 2 if 2 in (a,b) else 0 if 0 in (a,b) else 3)
assert not list(results)
print('54 Mortal')
PY
