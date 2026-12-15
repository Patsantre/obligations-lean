#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevisionLink
open Obligations.IndependentGuarantee Obligations.Audit.BookRevision

def number : Option (Quantity String) → Nat
 | none => 0
 | some (.fixed x) => x
 | _ => 99999

def main : IO Unit := do
  for stop in [false,true] do
    for retro in [false,true] do
      for t in [49:68] do
        for k in [t:68] do
          match snapshot stop retro ⟨t/4,t%4⟩ ⟨k/4,k%4⟩ with
          | .error _ => throw (IO.userError "unexpected state failure")
          | .ok (ext,int) => IO.println [number ext,number int]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=divergent=0
for stop,retro in product([False,True],repeat=2):
    for t in range(49,68):
        for k in range(t,68):
            ext=(0 if stop else 600) if t>=58 else 400
            inner=ext if k>=62 and (retro or t>=62) else 400
            actual=json.loads(next(results))
            assert actual==[ext,inner],(stop,retro,t,k,actual)
            count+=1
            divergent+=int(ext!=inner)
assert not list(results)
print(count,"snapshots,",divergent,"different versions")
PY
