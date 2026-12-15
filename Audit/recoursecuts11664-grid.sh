#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRecourseCutsComplete
open Obligations Obligations.Audit BookRecourseCuts PluralObligation

def mkCase (l x y m : Nat) : Case 4 20 :=
  let z := 5-l
  let vs := match m with
    | 0 => [row x y z]
    | 1 => [row x 0 z,row 0 y z]
    | 2 => [row x y (z+1)]
    | _ => [row x 0 z,row 0 y z,row y x z]
  ⟨Division.equal 4 5,0,3,by decide,min l 5,Nat.min_le_right _ _,vs⟩

def main : IO Unit := do
  for l in [:6] do
    for x in [:9] do
      for y in [:9] do
        for m in [:4] do
          let u := mkCase l x y m
          let mask := ([0,1,2,3] : List (Fin 4)).foldl (fun a j =>
            4*a + 2*(allows u j 1).toNat + (allows u j 0).toNat) 0
          for (p,t,q) in [(8,0,11),(8,0,12),(8,0,15),(8,1,11),(0,0,20),(20,0,0)] do
            let es : List (Account.ExternalEvent 4) :=
              (if p = 0 then [] else [.satisfied 0 p]) ++ (if t = 0 then [] else [.satisfied 1 t])
            let a := closing es 0 q 20
            IO.println s!"{(accepts u).toNat} {(fixed u).toNat} {mask} {(ready es u q).toNat} {a.1.claimAmount 2} {a.2}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=unique=ambiguous=impossible=0
for l,x,y,m in itertools.product(range(6),range(9),range(9),range(4)):
    z=5-l
    vs=[[(x,y,z)],[(x,0,z),(0,y,z)],[(x,y,z+1)],[(x,0,z),(0,y,z),(y,x,z)]][m]
    options=[]
    for a,b,c in itertools.product(range(2),repeat=3):
        costs=[5+l//3+k for k in (a,b,c)]+[z]
        if sum(costs)==20 and all(d==z and i<=costs[1] and j<=costs[2] for i,j,d in vs):
            options.append((a,b,c,0))
    mask=0
    for j in range(4):
        mask=4*mask+sum(1<<k for k in {w[j] for w in options})
    for p,t,q in [(8,0,11),(8,0,12),(8,0,15),(8,1,11),(0,0,20),(20,0,0)]:
        charged=min(q,20-p-t)
        expected=[int(bool(options)),int(len(options)==1),mask,int(bool(options) and p+charged==20),20-p-t-charged,q-charged]
        actual=list(map(int,next(rows).split()))
        assert expected==actual,(l,x,y,m,p,t,q,actual,expected)
        count+=1
        unique+=len(options)==1
        ambiguous+=len(options)>1
        impossible+=not options
assert count==11664 and next(rows,None) is None
print('recoursecuts',count,unique,ambiguous,impossible)
PY
