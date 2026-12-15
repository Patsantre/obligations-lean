#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookBeneficiarySolution
open Obligations.Audit.BookBeneficiary
def main : IO Unit := do
  for paid in [:6] do
    for loss in [:paid+2] do
      for i in [:6] do
        for j in [:6] do
          for m in [:6] do
            for k in [:6] do
              let rows : List Point := [⟨i,m⟩,⟨j,k⟩]
              let result := (List.range 6).map fun n =>
                match rangeAt paid loss rows n with
                | none => 0
                | some (l,u) => 1+10*l+u
              IO.println result
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from itertools import accumulate
total=valid=partial=0
for paid in range(6):
    for loss in range(paid+2):
        paths=[list(accumulate(xs,initial=0)) for xs in product([0,1],repeat=paid) if sum(xs)==loss]
        for i,j,m,k in product(range(6),repeat=4):
            choices=[p for p in paths if max(i,j)<=paid and p[i]==m and p[j]==k]
            for n,code in enumerate(json.loads(next(results))):
                values={p[n] for p in choices if n<=paid}
                if values:
                    valid+=1
                    partial+=len(values)>1
                    assert values==set(range(min(values),max(values)+1))
                    assert code==1+10*min(values)+max(values)
                else: assert code==0
                total+=1
assert not list(results)
print(total,"intervals,",valid,"valid,",partial,"ambiguous")
PY
