#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevisitPath
open Obligations.Audit Obligations.Audit.BookRevisit Obligations.Audit.ReturnCapacity
open Obligations.Audit.ReturnRegister Obligations.IndependentGuarantee.Variation
def showRows (ps : List (Posting Nat)) :=
  String.intercalate "," (ps.bind fun p => (List.range 3).map fun k => toString (p.share k))
def main : IO Unit := do
  for a in [1,2,3] do
    for b in [1,2,3] do
      for c in [1,2,3] do
        let ls : List (RecoveryLine Nat) :=
          [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩,⟨⟨1,2⟩,2,c,c⟩,⟨⟨3,0⟩,0,1,1⟩]
        for p in [1,2,3] do
          for s in [0,1] do
            let old : List (Row Nat) := [⟨⟨3,2⟩,.surety,none,s⟩,⟨⟨2,1⟩,.principal,none,p⟩]
            let ps := allocate ls old
            let capA := ceiling ls old ps ⟨2,2⟩ 0
            for n in List.range 5 do
              let ns : List (Notice Nat) := [⟨⟨2,2⟩,⟨5,1⟩,.principal,0,n⟩,⟨⟨3,3⟩,⟨6,1⟩,.surety,1,b%2⟩]
              let mid := view old ⟨4,0⟩ ⟨5,1⟩ ns
              let late := view old ⟨4,0⟩ ⟨6,1⟩ ns
              for mask in List.range 8 do
                let lock := fun k : Nat => (mask / 2^k)%2 == 1
                let final := reconsider ls late lock ps
                let replay := (reconsider ls mid lock ps).bind (reconsider ls late lock)
                IO.println s!"{capA} {showRows ps} {final.map showRows |>.getD "x"} {replay.map showRows |>.getD "x"}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
def splits(n):
    return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
def decode(s):return tuple(map(int,s.split(','))) if s!='x' else None
rows=iter(open(sys.argv[1]))
count=kept=moved=blocked=impossible=diff=0
for a,b,c,p,s,n,mask in product(range(1,4),range(1,4),range(1,4),range(1,4),range(2),range(5),range(8)):
    cap,prev,out,staged=next(rows).split()
    prev,out,staged=map(decode,(prev,out,staged))
    def feasible(n,m):
        return {x+y for x,y in product(splits(p),splits(s))
            if x[0]+n<=a and x[1]<=b and x[2]<=c and
            x[0]+n+y[0]<=a+1 and x[1]+y[1]+m<=b and x[2]+y[2]<=c}
    assert prev in feasible(0,0)
    assert int(cap)==max(i for i in range(a+1) if prev in feasible(i,0))
    valid=feasible(n,b%2)
    allowed={v for v in valid if all(v[j]==prev[j] for j in range(6) if mask & (1<<(j%3)))}
    for choice in (out,staged):
        assert (choice in allowed if allowed else choice is None),(a,b,c,p,s,n,mask,choice,allowed)
        if prev in valid: assert choice==prev
    count+=1
    kept+=prev in valid
    moved+=bool(allowed) and prev not in valid
    blocked+=bool(valid) and not allowed
    impossible+=not valid
    diff+=out!=staged
assert next(rows,None) is None and count==kept+moved+blocked+impossible==6480
print('revisit6480',count,kept,moved,blocked,impossible,diff)
PY
