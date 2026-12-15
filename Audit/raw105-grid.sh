#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRawTests
open Obligations.Audit.BookRaw Obligations.Audit.BookVariable
def main : IO Unit := do
  for paid in [:7] do
    for loss in [:8] do
      for n in [:8] do
        for bank in [:7] do
          for principal in [:7] do
            for other in [:2] do
              for xs in [[],[⟨1,0⟩],exampleRows] do
                match checked paid loss n 3 (some ⟨bank,principal,other⟩) xs with
                | some (l,u) => IO.println s!"{l} {u}"
                | none => IO.println "-"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from itertools import combinations
ok=total=0
for paid,loss,n in product(range(7),range(8),range(8)):
    for b,p,s,xs in product(range(7),range(7),range(2),[[],[(1,0)],[(3,1),(5,3)]]):
        expected='-'
        if n<=paid and s==0 and b+p==loss:
            for units in combinations(range(paid),loss):
                if sum(t<n for t in units)!=p: continue
                if all(i<=n and sum(t<i for t in units)==v for i,v in xs):
                    expected=f'{b-3} {b-3}'
                    ok+=1
                    break
        assert next(results).strip()==expected,(paid,loss,n,b,p,s,xs)
        total+=1
assert not list(results)
print(total,'reported allocations',ok,'admitted')
PY
