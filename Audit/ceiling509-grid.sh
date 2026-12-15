#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCeilingTests
open Obligations.Audit.BookCeiling
def main : IO Unit := do
  for loss in [:12] do
    for law in [:12] do
      for limit in [:12] do
        for intent in [none,some false,some true] do
          match run loss law limit intent with
          | .ok n => IO.println n
          | .error .intentEvidence => IO.println 99
          | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for loss,law,lim,intent in product(range(12),range(12),range(12),[None,False,True]):
    a=min(loss,law)
    b=min(a,lim)
    assert int(next(results))==(99 if intent is None and a!=b else a if intent else b)
assert not list(results)
print('5184 limits')
PY
