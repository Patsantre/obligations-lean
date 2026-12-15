#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSlotTests
open Obligations ChoiceTiming ChoiceOfPerformance Audit.BookSlot

def ranges : List Span :=
  [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨1,1,by decide⟩,⟨1,2,by decide⟩,⟨2,2,by decide⟩]

def form (i d : Nat) : Form :=
  match i with
  | 0 => .notice .debtor (.received d)
  | 1 => .notice .creditor (.received d)
  | 2 => .notice .thirdParty (.received d)
  | _ => .byPerformance d

def main : IO Unit := do
  for h in [Holder.debtor,.creditor,.thirdParty] do
    for d in [0,1,4,5,6] do
      for k in [:4] do
        for a in ranges do
          for b in ranges do
            for c in ranges do
              let rows : List (Row Bool) := [
                ⟨a,⟨form k d,false⟩⟩,
                ⟨b,⟨form 1 5,true⟩⟩,
                ⟨c,⟨form 3 5,false⟩⟩,
                ⟨b,⟨form 1 5,false⟩⟩,
                ⟨a,⟨form 3 5,true⟩⟩]
              let result := read h 5 rows
              IO.println (String.intercalate "," (result.map fun x => toString (2*x.1 + (if x.2 then 1 else 0))))
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
ranges=[range(a,b+1) for a in range(3) for b in range(a,3)]
cases=ambiguous=0
for h,d,k,a,b,c in product(range(3),[0,1,4,5,6],range(4),ranges,ranges,ranges):
    rows=[(d,k,0,a),(5,1,1,b),(5,3,0,c),(5,1,0,b),(5,3,1,a)]
    rows=[r for r in rows if 1<=r[0]<=5 and
          (([0,1,2,0][r[1]]==h) if r[0]<=4 else r[1]==(1 if h==0 else 3))]
    possible=set()
    for times in product(*(r[3] for r in rows)):
        stamps=[(r[0],t) for r,t in zip(rows,times)]
        for row,stamp in zip(rows,stamps):
            if stamp==min(stamps):
                possible.add(2*row[0]+row[2])
    got=set(map(int,filter(None,next(results).split(','))))
    assert got==possible,(h,d,k,rows,got,possible)
    cases+=1
    ambiguous+=len(possible)>1
assert next(results,None) is None
print('cases',cases,'ambiguous',ambiguous)
PY
