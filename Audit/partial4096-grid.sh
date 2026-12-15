#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCutPartial
open Obligations.Audit.BookCutPartial
open Obligations.Audit.BookCutPosition Obligations.Audit.BookCutJoint
open Obligations.Audit.BookFilingIdentity
open Obligations.Audit.BookFilingUnits
open Obligations.Audit.BookFilingIntersection
open Obligations.Audit.BookAfterCut (early late)
open Obligations.Surety.Deadline (Band)
abbrev Piece := {b : Band // valid b}
def parts : List Piece :=
  [0,50,250,400].bind fun i => [100,300].map fun w =>
    ⟨⟨1400+min i 400,1400+min i 400+min w 300⟩,by unfold valid; simp only; omega⟩


def dossier (x y z : Piece) (a b c : Bool) : Evidence where
  prior := []
  ids := [0,1,2]
  part := fun i => (if i = 0 then x else if i = 1 then y else z).val
  before := fun i j => decide (i < j) && (if i = 0 then (if j = 1 then a else b) else c)
  priorGood := by simp
  good := fun i _ => (if i = 0 then x else if i = 1 then y else z).property
  numbered := fun _ _ _ _ h => of_decide_eq_true ((Bool.and_eq_true ..).mp h).1

def main : IO Unit := do
  for x in parts do
    for y in parts do
      for z in parts do
        for a in [false,true] do
          for b in [false,true] do
            for c in [false,true] do
              let d := dossier x y z a b c
              let near := [Observation.mk (record early []) (by decide) 150 350,
                Observation.mk (record late []) (by decide) 25 150]
              IO.println s!"{(found d rows).toNat} {(found d near).toNat}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results";exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product,permutations
from pathlib import Path
import sys
parts=[set(range(i,i+w)) for i in (0,50,250,400) for w in (100,300)]
data=Path(sys.argv[1]).read_text().splitlines()
assert len(data)==4096
exact=interval=0
for row,(pieces,bits) in zip(data,product(product(parts,repeat=3),product([0,1],repeat=3))):
    edges=[pair for bit,pair in zip(bits,[(0,1),(0,2),(1,2)]) if bit]
    amounts=set()
    for p in permutations(range(3)):
        if any(p.index(i)>p.index(j) for i,j in edges): continue
        covered=set()
        for i in p:
            covered.update(pieces[i])
            amounts.add((min(500,len(covered)),min(300,len(covered-set(range(400))))))
    ok=(100,0) in amounts
    near=any(150<=x<=350 and 25<=y<=150 for x,y in amounts)
    assert list(map(int,row.split()))==[int(ok),int(near)],(row,bits,amounts)
    exact+=ok
    interval+=near
print('partial4096',len(data),'exact',exact,'interval',interval)
PY
