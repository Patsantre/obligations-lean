#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReleaseService
open Obligations.IndependentGuarantee.Termination Obligations.Audit.BookRelease
def fact (k : Ground) (n : Nat) : Fact :=
  ⟨k,⟨n/4,if n%4==0 then none else some (n%4-1)⟩⟩
def main : IO Unit := do
  for x in [:12] do
    for y in [:12] do
      for z in [:12] do
        let fs := [fact .other x,fact (.statutory .paid) y,fact (.statutory .expired) z]
        IO.println (fs.map fun f =>
          (if (firstEvents fs).contains f then 1 else 0)+(if fixed fs f then 2 else 0))
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
ties=0
for xs in product(range(12),repeat=3):
    all_orders=product(*[[(x//4,t) for t in (range(4) if not x%4 else [x%4-1])] for x in xs])
    opts=[{i for i,t in enumerate(ts) if t==min(ts)} for ts in all_orders]
    maybe=set.union(*opts)
    must=set.intersection(*opts)
    ties+=len(maybe)>1
    assert json.loads(next(results))==[int(i in maybe)+2*int(i in must) for i in range(3)]
assert not list(results)
print("1728 triples,",ties,"with multiple candidates")
PY
