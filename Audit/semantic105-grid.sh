#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSemanticTests
open Obligations.Audit.BookSemantic Obligations.Audit.BookUnified
def main : IO Unit := do
  for x in [0,360,400,410,420,430] do
    for a in [0,10,20,25,30,40,50] do
      for y in [360,400,410,420,430] do
        for b in [10,20,25,30,40,50] do
          let xs : List Obligations.Audit.BookBeneficiary.Point := [⟨x,a⟩,⟨y,b⟩]
          if chronological ⟨0,0⟩ xs then
            IO.println s!"{answer xs}|{openShare xs}"
          else IO.println "invalid"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
accepted=gaps=0
for x,a,y,b in product([0,360,400,410,420,430],[0,10,20,25,30,40,50],[360,400,410,420,430],[10,20,25,30,40,50]):
    line=next(results).strip()
    values=[50-z for z in range(51) if x<=y<=420 and 0<=a<=x and 0<=b-a<=y-x and 0<=z-b<=420-y and 0<=50-z<=30]
    if values:
        accepted+=1
        gaps+=len(values)>1
        assert line==str(max(values))+'|'+str(len(values)>1).lower()
    else:
        assert line=='invalid'
assert not list(results)
print('1260 ordered histories,',accepted,'admitted,',gaps,'open,',accepted-gaps,'settled')
PY
