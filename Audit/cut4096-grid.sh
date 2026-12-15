#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCutJoint
open Obligations.Audit.BookCutPosition Obligations.Audit.BookCutJoint
open Obligations.Audit.BookFilingIdentity
open Obligations.Audit.BookFilingUnits
open Obligations.Audit.BookFilingIntersection
open Obligations.Audit.BookAfterCut (early late)
open Obligations.Surety.Deadline (Band)
abbrev Piece := {b : Band // valid b}
def parts : List Piece :=
  [0,50,250,400].bind fun i => [0,100,200,300].map fun w =>
    ⟨⟨1400+min i 400,1400+min i 400+min w 300⟩,by unfold valid; simp only; omega⟩

def main : IO Unit := do
  for x in parts do
    for y in parts do
      for z in parts do
        let s : HistoryAtCut := ⟨[x.val],[y.val,z.val],by
          intro b h; simp at h
          rcases h with rfl|rfl|rfl
          · exact x.property
          · exact y.property
          · exact z.property⟩
        let a := record early []
        let b := record late []
        let v := view a s
        let w := view b s
        let d := detailed v v.filings
        let e := detailed w w.filings
        let ok := scan s rows 2
        IO.println s!"{d.confirmed} {d.undecided} {e.confirmed} {e.undecided} {value a s 0} {value a s 1} {value a s 2} {value b s 0} {value b s 1} {value b s 2} {ok.toNat}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
parts=[set(range(i,i+w)) for i in (0,50,250,400) for w in (0,100,200,300)]
data=Path(sys.argv[1]).read_text().splitlines()
assert len(data)==4096
holes=conflicts=success=0
for row,(x,y,z) in zip(data,product(parts,repeat=3)):
    totals=[x,x|y,x|y|z]
    a=list(map(len,totals))
    b=[len(t-set(range(400))) for t in totals]
    raw=[a[0],a[2]-a[0],b[0],b[2]-b[0]]
    a=[min(500,n) for n in a]
    b=[min(300,n) for n in b]
    ok=(100,0) in zip(a,b)
    assert list(map(int,row.split()))==raw+a+b+[int(ok)],row
    holes+=a[-1]-a[0]+1>len(set(a))
    conflicts+=100 in a and 0 in b and not ok
    success+=ok
print('cut4096',len(data),'holes',holes,'conflicts',conflicts,'success',success)
PY
