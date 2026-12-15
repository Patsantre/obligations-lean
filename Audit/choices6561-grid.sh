#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookOptionCoverIntake
import Audit.BookEnumerateTests
open Obligations.Audit.BookOptionCover Obligations.Audit.BookEnumerate
def vals : List Nat := [0,1,2]
def opts (n : Nat) : List Nat := if n == 2 then [0,1] else [n]
def edge (x n : Nat) : Option Nat := if n == 2 then none else some ((x+n)%2)
abbrev Row := Nat → Option Nat
def reports (a b c d e : Nat) (w : Nat → Nat) : List Row :=
  [fun k => if k == 0 then some (w 0) else if k == 2 then edge (w 0) c else none,
   fun k => if k == 1 then some (w 1) else if k == 0 then edge (w 1) a else none,
   fun k => if k == 2 then some (w 2) else if k == 1 then edge (w 2) b else none,
   fun k => if k == 0 then edge 0 d else none,
   fun k => if k == 1 then edge 0 e else none]
def main : IO Unit := do
  let awards := intended.filterMap id
  let losses := (divisions ⟨30,420,0⟩ 50).map (fun h => h.bank)
  let due := (charges ⟨20,25,10,some 21,.unresolved,5⟩).map Prod.snd
  let active := filing ⟨50,4,6,1⟩
  let picks := fun i : Nat => if i == 0 then awards else if i == 1 then losses else due
  let plans := expand (U := fun _ : Nat => Nat) picks (fun _ => 0) vals
  for w in plans do
    let line : List Row := vals.map fun i _ => some (w i)
    let passed := test (Y := fun _ : Nat => Nat) [0] [line]
    IO.println s!"{w 0} {w 1} {w 2} {passed} {active}"
  for l in [4,5] do
   for r in [4,5] do
    for i in [3,4,5,6,7,8] do
     for j in [3,4,5,6,7,8] do
      let req := Obligations.Audit.BookEffective.check [(⟨50,l,6,1⟩,i),(⟨50,r,6,1⟩,j)]
      IO.println s!"{req}"
  for x in vals do
   for y in vals do
    for z in vals do
     let m := fun i : Nat => opts (if i == 0 then x else if i == 1 then y else z)
     let ws := expand (U := fun _ : Nat => Nat) m (fun _ => 0) vals
     for a in vals do
      for b in vals do
       for c in vals do
        for d in vals do
         for e in vals do
          let ts := ws.map (reports a b c d e)
          let yes := test (Y := fun _ : Nat => Nat) vals ts
          let count := (ts.filter (Obligations.Audit.BookBasis.check (V := fun _ : Nat => Nat) vals)).length
          IO.println s!"{ws.length} {total (U := fun _ : Nat => Nat) m vals} {count} {yes}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys

lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==6561+1736+144
sample,lines=lines[:1736],lines[1736:]
expected=sorted(f'{i} {j} {k} {str(i==j==k).lower()} {list(range(7,3,-1))}' for i,j,k in product(range(12,40),range(31),[16,30]))
assert sorted(sample)==expected, (sample[:2],sample[-2:])
print('chapter3',len(sample),'shared',sum('true' in x for x in sample),file=sys.stderr)
requests,lines=lines[:144],lines[144:]
for answer,(l,r,i,j) in zip(requests,product([4,5],[4,5],range(3,9),range(3,9))):
    expected=l<=i<=7 and r<=j<=7 and (l!=r or i==j)
    assert answer==str(expected).lower()
assert len(lines)==6561
ok=trap=0
for line,(x,y,z,a,b,c,d,e) in zip(lines,product(range(3),repeat=8)):
    menus=[[0,1] if i==2 else [i] for i in (x,y,z)]
    cases=list(product(*menus))
    def tests(i,j,k):
        return [a==2 or i^j==a,b==2 or j^k==b,c==2 or k^i==c,d==2 or i==d,e==2 or j==e]
    n=sum(all(tests(*w)) for w in cases)
    want=f'{len(cases)} {sum(map(len,menus))} {n} {str(n>0).lower()}'
    assert line==want, (line,want,x,y,z,a,b,c,d,e)
    ok+=n>0
    trap+=not n and all(any(tests(*w)[i] for w in cases) for i in range(5))
assert trap>0
print('choices6561',len(lines),'joint',ok,'inconsistent',len(lines)-ok,'pairwise_only',trap,'requests',len(requests),'accepted',requests.count('true'),'chapter3',len(sample),'shared',sum('true' in x for x in sample))
PY
