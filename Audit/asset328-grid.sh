#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAssetTests
open Obligations.SecurityPayment Obligations.Audit.BookReserve
def main : IO Unit := do
  let assets : List (Asset Nat) := [ .money 1,.shares 1,.bonds 1,.otherSecurity 1,.goods 1,.individual 1,
    .money 2,.shares 2,.bonds 2,.otherSecurity 2,.goods 2,.individual 2 ]
  for a in assets do
    for b in assets do
      for kind in [Basis.payment,.loss,.penalty,.difference1062,.delivery,.scheduledPayment 3] do
        for r in [0,6,12] do
          match report (file a b kind r) 4 with
          | .inl .asset => IO.println "[]"
          | .inr (h,t,u,some d) => IO.println [h,t,u,d]
          | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
active=0
for a,b,kind,r in product(range(12),range(12),range(6),[0,6,12]):
    ok=a==b and a%6!=5 and ((a%6==0)==(kind!=4))
    u=min(8,max(0,10-r)) if ok else 0
    active+=u>0
    assert json.loads(next(results))==([] if a%6==5 else [0,10-u,u,8-u]), (a,b,kind,r)
assert not list(results)
print('2592 histories,',active,'with credit')
PY
