#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCreditorCutsComplete
open Obligations Obligations.Audit SolidaryCreditors BookCreditorCuts

def notices (mode : Nat) : List (Demand 2) :=
  [⟨0,.received 0,true⟩,⟨1,.deemedDelivered 1,true⟩,⟨0,.received 2,true⟩,
   ⟨1,.received 2,true⟩,⟨0,.received 1,decide (mode = 0)⟩,⟨1,.received 0,decide (mode = 1)⟩]

def obs (day x : Nat) : Log 2 :=
  match x with
  | 0 => []
  | 1 => [⟨day,.free⟩]
  | 2 => [⟨day,.one 0⟩]
  | 3 => [⟨day,.one 1⟩]
  | _ => [⟨day,.competing⟩]

def main : IO Unit := do
  for mode in [:3] do
    for v in [:4] do
      let t : Terms 2 := ⟨v / 3,fun j => if j = 0 then v % 3 else v / 2⟩
      let pool := notices mode
      for a in [:5] do
        for b in [:5] do
          let pri := obs 1 a ++ obs 2 b
          for c in [:5] do
            for d in [:5] do
              let alt := obs 0 c ++ obs 2 d
              let f := possible t pool pri alt
              let code := [test t pool pri alt,f false 2 0,f false 2 1,f true 2 0,f true 2 1].foldl
                (fun z k => 2*z+k.toNat) 0
              IO.println code

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=joint=additional=blocked=0
for mode,v in itertools.product(range(3),range(4)):
    pool=[(0,0),(1,1),(0,2),(1,2)]+[(0,1)]*(mode==0)+[(1,0)]*(mode==1)
    histories=set()
    for selected in itertools.product([False,True],repeat=len(pool)):
        seen=[(i,t) for keep,(i,t) in zip(selected,pool) if keep and t>=max(v//3,[v%3,v//2][i])]
        def route(day,priority):
            when=min((t for i,t in seen),default=day) if priority else day
            ids={i for i,t in seen if t<=day and t<=when}
            return 1 if not ids else 4 if len(ids)==2 else 2+next(iter(ids))
        histories.add((route(1,False),route(2,False),route(0,True),route(2,True)))
    for spec in itertools.product(range(5),repeat=4):
        allowed=[h for h in histories if all(x==0 or x==y for x,y in zip(spec,h))]
        mask=int(bool(allowed))
        for j in (1,3):
            for i in (0,1):
                mask=2*mask+any(h[j] in (1,2+i) for h in allowed)
        actual=int(next(rows))
        assert mask==actual,(mode,v,spec,actual,mask)
        count+=1
        joint+=bool(allowed)
        additional+=bool((mask&3)&~((mask>>2)&3))
        blocked+=mask==16
assert count==7500 and next(rows,None) is None
print("creditorcuts",count,joint,additional,blocked)
PY
