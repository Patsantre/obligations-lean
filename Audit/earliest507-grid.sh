#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarliestTests
open Obligations.Damages.IndividualDelivery
def main : IO Unit := do
  let intervals := (List.range 5).bind fun i => ((List.range 5).filter (· >= i)).map fun j => (i,j)
  for a in intervals do
    for b in intervals do
      for c in intervals do
        let live := [(0,a),(1,b),(2,c)]
        let cs := creationCandidates live (fun x => ⟨x.2.1,0⟩) (fun x => ⟨x.2.2,0⟩)
        IO.println (cs.map Prod.fst)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from itertools import combinations_with_replacement
for xs in product(list(combinations_with_replacement(range(5),2)),repeat=3):
    allsets=[{i for i,t in enumerate(d) if t==min(d)} for d in product(*(range(a,b+1) for a,b in xs))]
    got=json.loads(next(results))
    assert got==sorted(set.union(*allsets)) and set(got) in allsets
assert not list(results)
print('3375 interval triples')
PY
