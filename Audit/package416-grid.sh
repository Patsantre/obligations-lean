#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPackageTests
open Obligations.Audit.BookPackage
def main : IO Unit := do
  for bad in [[],["цена"],["работы"],["цена","работы"]] do
    for sep in [none,some false,some true] do
      for cut in [8:25] do
        for known in [cut:25] do
          match flags bad sep cut known with
          | .ok (a,b,c,d) => IO.println [a.toNat,b.toNat,c.toNat,d.toNat]
          | .error .severabilityEvidence => IO.println "[]"
          | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=0
for bad,sep,cut in product(range(4),range(3),range(8,25)):
    for known in range(cut,25):
        if cut<10: ans=[0]*4
        elif not bad or known<18: ans=[1,1,0,0]
        elif sep and known<22: ans=[]
        elif sep==2: ans=[int(not bad&1),int(not bad&2),bad&1,bad>>1]
        else: ans=[0,0,1,1]
        assert json.loads(next(results))==ans,(bad,sep,cut,known,ans)
        n+=1
assert not list(results)
print(n,'construction decisions')
PY
