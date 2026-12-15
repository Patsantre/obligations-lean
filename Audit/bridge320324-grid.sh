#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBridgeTests
open Obligations.Audit.BookBridge
def main : IO Unit := do
  for paid in [:7] do
    for loss in [:paid+2] do
      for burden in [:paid+2] do
        for prev in [:paid+2] do
          for approved in [0,3,7] do
            for full in [false,true] do
              let c : Case := ⟨paid,2,approved,loss,[⟨2,1⟩],burden⟩
              IO.println (amounts (if full then .full else .none) [⟨6,2,0,prev⟩] c)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from itertools import accumulate
total=ok=multiple=0
for paid in range(7):
    curves=[list(accumulate(bits,initial=0)) for bits in product(range(2),repeat=paid)]
    for loss,burden,prev,approved,full in product(range(paid+2),range(paid+2),range(paid+2),[0,3,7],range(2)):
        expected=set()
        for k in range(8):
            if full*2+min(k,4)!=prev: continue
            covered=sum((i<2 and full) or (i>=2 and (i<approved or i<2+k)) for i in range(paid))
            for f in curves:
                if paid>=2 and f[2]==1 and f[-1]==loss:
                    expected.update(n for n in range(2,covered+1) if f[n]==burden)
        assert json.loads(next(results))==sorted(expected,reverse=True),(paid,loss,burden,prev,approved,full)
        total+=1
        ok+=bool(expected)
        multiple+=len(expected)>1
assert not list(results)
print(total,'files,',ok,'feasible,',multiple,'with multiple amounts')
PY
