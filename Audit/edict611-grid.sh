#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEdictTests
open Obligations.Audit.BookEdict
def main : IO Unit := do
  for a in [:3] do
    for b in [:3] do
      for c in [:3] do
        match status (Obligations.Audit.BookForgive.trit a) (Obligations.Audit.BookForgive.trit b) (Obligations.Audit.BookForgive.trit c) with
        | .ok .prohibitionLifted => IO.println 1
        | .ok .excludedByTermsOrNature => IO.println 2
        | .ok .restored => IO.println 3
        | .error (.factNeeded "u") => IO.println 0
        | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for a,b,c in product(range(3),repeat=3):
    assert int(next(results))==(0 if not a else 1 if a==2 else 2 if 2 in (b,c) else 0 if 0 in (b,c) else 3)
assert not list(results)
print('27 Edict')
PY
