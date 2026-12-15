#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDefenceTests
open Obligations.Audit.BookDefence

def bit (x i : Nat) : Bool := x / 2^i % 2 == 1

def readCase (x : Nat) : Data Nat Nat :=
  ⟨fun i => bit x (6+i), fun i g => bit x (2*i+g),
   fun i => bit x (9+i), fun i => bit x (12+i),
   fun g => bit x (15+g), fun g => bit x (17+g)⟩

def main : IO Unit := do
  for x in [:524288] do
    let d := readCase x
    IO.println (if decideFamily d [0,1,2] [0,1] then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out"
python3 - "$tmp/out" <<'PY'
import sys
results=iter(open(sys.argv[1]))
counts=[0]*5
for x in range(1<<19):
    baseline,accept,reject=[(x>>j)&7 for j in (6,9,12)]
    yes,no=(x>>15)&3,(x>>17)&3
    models=0
    for force in range(4):
        if force&yes!=yes or force&no: continue
        passes=baseline
        for i in range(3):
            if (x>>(2*i)) & force: passes &= ~(1<<i)
        if accept&passes==accept and not reject&passes: models+=1
    assert int(next(results))==bool(models),x
    counts[models]+=1
assert next(results,None) is None
print('families',sum(counts),'counts by number of models',counts)
PY
