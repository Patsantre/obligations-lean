#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEffectiveTable
open Obligations.Audit.BookEffective Obligations.Audit.SuretyConsistency
def rows : List FilingBounds := [⟨2,0,1,0⟩,⟨1,0,1,0⟩,⟨2,1,1,1⟩,⟨0,2,2,1⟩]
def choices := rows.bind fun d => [(d,0),(d,1)]
def main : IO Unit := do
  for a in choices do
    for b in choices do
      for c in choices do
        for d in choices do
          let ts := [a,b,c,d]
          IO.println (toString (check ts) ++ " " ++ toString (rows.map (assign ts)))

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
passed=conflicts=invalid=0
rows=[(2,0,1,0),(1,0,1,0),(2,1,1,1),(0,2,2,1)]
domains=[range(min(c,l),min(c,u+t)+1) for c,l,u,t in rows]
solutions=list(product(*domains))
for req in product(list(product(range(4),range(2))),repeat=4):
    flag,vals=next(results).split(' ',1)
    matches=[s for s in solutions if all(s[i]==x for i,x in req)]
    assert flag==('true' if matches else 'false')
    pairwise=all(any(s[i]==x and s[j]==y for s in solutions)
                 for i,x in req for j,y in req)
    assert pairwise==bool(matches)
    if matches:
        assert tuple(json.loads(vals))==min(matches)
        passed+=1
    elif all(x in domains[i] for i,x in req): conflicts+=1
    else: invalid+=1
assert next(results,None) is None
print('effective4096 4096',passed,conflicts,invalid)
PY
