#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookChoiceGroupsTogether
open Obligations Obligations.Audit BookRemedies BookChoiceGroups ChoiceOfPerformance
def answer (m : Menu) (ns : Mail) (gs : Grants) : Nat :=
  let test : List (Option Pick) := [none,some [0],some [3,0],some [4,1],some [0,3]]
  let f := BookRemedyRegister.exampleFile 6
  test.foldl (fun acc g =>
    16*acc + (possible 15 f g Bill m ns gs).toNat +
      2*(uniform 15 f g Bill m ns gs).toNat + 4*(strict 15 f g Bill m ns gs).toNat +
      8*(accepted 15 f g Bill m ns gs).toNat) 0

def main : IO Unit := do
  let grants : Grants := [(.contract,.creditor),(.statute,.thirdParty),(.otherAct,.debtor),(.statute,.creditor)]
  let sets := [[]] ++ grants.map (fun g => [g]) ++ grants.bind (fun g => grants.map fun h => [g,h])
  let actors := [Holder.debtor,.creditor,.thirdParty]
  let items : List Pick := [[0],[0,3],[3,0],[1,4],[1,1],[1,5],[0,1,2],[4,1]]
  let pool : Mail := actors.bind fun a => (items.zip (List.range 8)).map fun t => ⟨a,t.1,t.2 != 7⟩
  for gs in sets do
    for x in pool do
      for y in pool do
        IO.println s!"{answer single [x,y] gs} {answer twoOfFive [x,y] gs}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product, permutations
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*16
grants=[1,2,0,1]
items=[(0,),(0,3),(3,0),(1,4),(1,1),(1,5),(0,1,2),(4,1)]
pool=[(a,t,i!=7) for a in range(3) for i,t in enumerate(items)]
def first(p,order,n,k):
    for a,t,d in order:
        if d and a==p and len(t)==len(set(t))==k and max(t)<n:
            return tuple(sorted(t,reverse=True))
def check(gs,x,y,n,k):
    people=set(gs or [0])
    answers={first(p,order,n,k) for p in people for order in permutations([x,y])}
    v=0
    for g in [None,(0,),(3,0),(4,1),(0,3)]:
        c=(g in answers)+2*(answers=={g})+4*(len(people)==1 and g in answers)+8*(len(people)==1 and answers=={g})
        counts[c]+=1
        v=16*v+c
    return v
for size in range(3):
    for gs in product(grants,repeat=size):
        for x,y in product(pool,repeat=2):
            exp=[check(gs,x,y,3,1),check(gs,x,y,5,2)]
            got=list(map(int,next(rows).split()))
            assert got==exp,(gs,x,y,got,exp)
assert next(rows,None) is None and sum(counts)==120960
print("choicegroups120960",*counts)
PY
