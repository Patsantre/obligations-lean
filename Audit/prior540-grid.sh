#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPriorExample
open Obligations Obligations.Audit BookIndemnity BookPrior
def main : IO Unit := do
  let r := earlier 50
  let z := {r with value := some 50}
  let books : List Book := [[],[r],[r,r],[r,z],[z,{z with value := some 49}],
    [{r with key := "A"}],[{r with body := {r.body with bank := (left none).body.bank}}],
    [earlier 451],[earlier 450],[{r with body := {r.body with pool := "другая"}}],
    [earlier 10],[{r with value := some 40}]]
  for d in [14,20,25] do
    for p in [0,10,50,290,291] do
      for xs in books do
        for y in [none,some 100,some 150] do
          IO.println (test d p xs y)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=live=0
for d,p,k,y in product([14,20,25],[0,10,50,290,291],range(12),[None,100,150]):
    prior=[0,50,50,50,None,None,None,None,290,None,10,None][k]
    ok=15<=d<=25 and prior==p and any(p+140+b==290 and y in [None,b] for b in range(451))
    assert next(results).strip()==str(ok).lower(),(d,p,k,y)
    n+=1
    live+=ok
assert next(results,None) is None
print('prior540',n,'accepted',live)
PY
