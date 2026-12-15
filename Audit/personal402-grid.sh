#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPersonalTests
open Obligations.ClaimTransfer Obligations.Audit.BookPersonal
def main : IO Unit := do
  for ch in [Character.ordinary,.maintenance,.lifeOrHealth,.otherInseparable] do
    for law in [false,true] do
      for consent in [false,true] do
        match result ch law consent with
        | .ok (why,old,n,m,c) =>
          IO.println [if why == .personal then 1 else if why == .passed then 0 else 2,old.toNat,n,m,c]
        | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for ch,law,consent in product(range(4),range(2),range(2)):
    personal=int(ch!=0)
    assert json.loads(next(results))==[personal,personal,10000,1-personal,0 if personal or law or consent else 45]
assert not list(results)
print('16 title, history and cost combinations')
PY
