#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevokeEffect
open Obligations.IndependentGuarantee Obligations.Audit.BookRevoke
def main : IO Unit := do
  for f in [Form.original,.written,.oral,.channel] do
    for m in [Medium.oral,.paper,.electronic] do
      for approval in [false,true] do
        for d in [12:17] do
          for j in [:4] do
            for t in [d:17] do
              for u in [:4] do
                if d < t || j ≤ u then
                  match live f m approval ⟨d,j⟩ ⟨t,u⟩ with
                  | .ok (a,b) => IO.println [a,b]
                  | .error _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for f,m,a,d,j,t,u in product(range(4),range(3),range(2),range(12,17),range(4),range(12,17),range(4)):
    if (d,j)>(t,u): continue
    valid=(f<2 and m!=0) or (f==2 and m==0)
    expected=[not(valid and (d,j)>=(13+a,2)),not(valid and (d,j)>=(15,2))]
    v=json.loads(next(results))
    assert v==expected,(f,m,a,d,j,t,u,v,expected)
    count+=1
assert not list(results)
print('revoke315',count)
PY
