#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRemedyRegisterComplete
open Obligations Obligations.Audit BookRemedies BookRemedyRegister ChoiceOfPerformance
def groupCode (pre mid post : Mail) : Nat :=
  let answers : List (Option Goods) := [none,some .deliver,some .reducePrice,some .repairFree,some .reimburseRepair]
  answers.foldl (fun acc g =>
    4*acc + verdict 15 (exampleFile 6) g ⟨true,some 5,6⟩ pre mid post) 0

def main : IO Unit := do
  let actors := [Holder.debtor,.creditor,.thirdParty]
  let flags := [false,true]
  let acts := [Goods.deliver,.reducePrice,.repairFree,.reimburseRepair]
  let mut ns : Array (Notice Goods) := #[]
  for a in actors do
    for g in acts do
      for b in flags do
        ns := ns.push ⟨a,g,b⟩
  for x in ns do
    for y in ns do
      for z in ns do
        IO.println s!"{groupCode [] [x,y,z] []} {groupCode [x] [y,z] []} {groupCode [] [x,y] [z]} {groupCode [x] [] [y,z]}"
  for c in flags do
    for a in actors do
      for w in [Work.original,.correct,.redo] do
        for action in flags do
          for good in flags do
            for loss in [0,1,6,11,15] do
              for paid in [0,1,6,11,15] do
                let f : File := ⟨c,a,if action then .perform w else .refrain w,good,loss,paid⟩
                let x := account f
                for d in [-1,0,30,31] do
                  let tests := [x,{x with accept := !x.accept},{x with lossDue := some (loss+1)},
                    {x with credited := x.credited+1}]
                  let code := tests.foldl (fun acc t => 4*acc + verdict d f none t [] [] []) 0
                  IO.println s!"{x.accept} {x.lossDue.getD 99} {x.credited} {code}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product, permutations
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*4
def pack(codes):
    n=0
    for x in codes:
        counts[x]+=1
        n=4*n+x
    return n
def first(messages):
    return next((g for actor,g,delivered in messages if actor==1 and g!=1 and delivered),0)
def check(pre,mid,post):
    choices={first(pre+order+post) for order in permutations(mid)}
    return pack(3 if choices=={g} else 2 if g in choices else 1 for g in range(5))
for x,y,z in product(product(range(3),range(1,5),range(2)),repeat=3):
    expected=[check((),(x,y,z),()),check((x,),(y,z),()),check((),(x,y),(z,)),check((x,),(),(y,z))]
    got=list(map(int,next(rows).split()))
    assert got==expected,(x,y,z,got,expected)
assert sum(counts)==276480
amounts=[0,1,6,11,15]
for c,a,w,action,proper,loss,paid,d in product(range(2),range(3),range(3),range(2),range(2),amounts,amounts,[-1,0,30,31]):
    accept=bool(c and a==0 and w==2 and action and proper)
    due=max(0,loss-paid) if accept else 99
    credited=min(loss,paid) if accept else 0
    expected=pack([0]*4 if not c else [3 if 0<=d<=30 else 1,1,1,1])
    fields=next(rows).split()
    assert fields==[str(accept).lower(),str(due),str(credited),str(expected)],(fields,c,a,w,action,proper,loss,paid,d)
assert next(rows,None) is None and sum(counts)==305280
print("remedyregister305280",*counts)
PY
