#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCellTests
open Obligations Obligations.Audit BookIndemnity BookApportion BookCell
def oldRule (k : Nat) : Rules := fun _ id j n =>
  if id = "C" then match k with
    | 1 => decide (j ≠ "II" ∨ n = 0)
    | 2 => decide (j ≠ "I" ∨ n ≤ 49)
    | 3 => decide (j ≠ "II" ∨ n > 0)
    | _ => true
  else true
def condition (k : Nat) : Policy := fun id j n =>
  match k with
  | 1 => decide (id ≠ "A" ∨ j ≠ "I" ∨ n = 0)
  | 2 => decide (id ≠ "B" ∨ j ≠ "II" ∨ n = 0)
  | 3 => decide (j ≠ "I" ∨ n % 2 = 0)
  | 4 => decide (j ≠ "II" ∨ n ≥ 1)
  | 5 => decide (id ≠ "A" ∨ j ≠ "I" ∨ n = 60)
  | 6 => decide (id ≠ "B" ∨ j ≠ "I" ∨ n = 50)
  | 7 => decide (id ≠ "B" ∨ j ≠ "II" ∨ n = 51)
  | _ => true
def main : IO Unit := do
  for k in List.range 4 do
    for x in [0,10,60,110,111] do
      for y in [0,1,50,60,100,101] do
        for w in List.range 8 do
          IO.println (BookCell.test (oldRule k) (fun p i j n =>
            minimum x y p i j n && condition w i j n))
  for x in List.range 6 do
    for y in List.range 6 do
      for a in [none,some 0,some 1,some 2,some 4] do
        for b in [none,some 0,some 1,some 2,some 4] do
          let rows := [{left a with body := {(left a).body with eligible := 3}},
                       {right b with body := {(right b).body with eligible := 3}}]
          for w in List.range 8 do
            IO.println (inspectPhase (fun _ => two x y 0 0) (fun _ => condition w)
              (fun _ => ⟨"поставка","фонд",x+y,0⟩) (fun _ => (two x y 0 0).face) rows rows)
  for (x,y) in [(60,60),(60,50),(60,0)] do
    IO.println (valuesAt x y)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
def allow(w,i,j,k,l):
    return [True,i==0,l==0,i%2==k%2==0,j>=1 and l>=1,i==60,k==50,l==51][w]
n=live=small=found=0
for old,x,y,w in product(range(4),[0,10,60,110,111],[0,1,50,60,100,101],range(8)):
    expected=old in (0,1) and any(i>=x and 110-i>=y and allow(w,i,140-i,110-i,i-10) for i in range(10,111))
    assert next(results).strip()==str(expected).lower(),(old,x,y,w)
    n+=1
    live+=expected
for x,y,a,b,w in product(range(6),range(6),[None,0,1,2,4],[None,0,1,2,4],range(8)):
    expected=any(i+j<=3 and k+l<=3 and i+k<=x and j+l<=y and
        i+j+k+l==min(x+y,6) and a in (None,i+j) and b in (None,k+l) and allow(w,i,j,k,l)
        for i,j,k,l in product(range(4),repeat=4))
    assert next(results).strip()==str(expected).lower(),(x,y,a,b,w)
    small+=1
    found+=expected
for x,y in [(60,60),(60,50),(60,0)]:
    assert json.loads(next(results))==[i for i in range(110,9,-1) if x<=i and y<=110-i]
assert next(results,None) is None
print('cell960',n,'accepted',live,'small',small,'feasible',found,'lists',3)
PY
