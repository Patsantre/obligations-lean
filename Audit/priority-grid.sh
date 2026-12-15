#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPriorityTests
open Obligations.Audit.BookPriority

def key : Level → Nat
  | .supply => 0
  | .sale => 1
  | .named => 2
  | .contract => 3
  | .obligations => 4
  | .transactions => 5
  | .similar => 6
  | .principles => 7
  | .tort => 8
  | .enrichment => 9
  | .corporate => 10
  | .restitution => 11

def code : Result → Nat
  | .chosen i => 10 + key i
  | .excluded i => 30 + key i
  | .unknown i => 50 + key i
  | .exhausted => 0

def decode (n : Nat) : Status :=
  match n % 4 with
  | 0 => .absent
  | 1 => .applicable
  | 2 => .excluded
  | _ => .unknown

def position (i : Level) : List Level → Nat
  | [] => 0
  | x :: xs => if i = x then 0 else position i xs + 1

def main : IO Unit := do
  for g in [Origin.supply,.namedContract,.tort,.enrichment,.corporate,.restitution] do
    let levels := route g
    for n in [:4 ^ levels.length] do
      let status := fun l => decode (n / 4 ^ (position l levels))
      IO.println (code (search status levels))
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
count = 0
for levels in [[0,1,3,4,5,6,7], [2,3,4], [8,4], [9,4], [10,4], [11,4]]:
    for n in range(4**len(levels)):
        # Fold from the least specific to the most specific level.
        expected = 0
        for i in reversed(range(len(levels))):
            state = (n >> (2*i)) & 3
            if state:
                expected = (0,10,30,50)[state] + levels[i]
        value = int(next(results))
        if expected != value:
            raise ValueError((levels,n,expected,value))
        count += 1
if next(results, None) is not None or count != 16512:
    raise ValueError(count)
print("Совпадений с независимым расчётом", count)
PY
