#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevisitClash
open Obligations.Audit Obligations.Audit.BookRevisit Obligations.Audit.ReturnCapacity
open Obligations.Audit.ReturnRegister Obligations.IndependentGuarantee.Variation
def printRow (ps : List (Posting Nat)) :=
  String.intercalate "," ((List.range 3).map fun k => toString (used ps ⟨2,1⟩ k))
def main : IO Unit := do
  for a in [1,2,3] do
    for b in [1,2,3] do
      for c in [1,2,3] do
        let ls : List (RecoveryLine Nat) :=
          [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩,⟨⟨1,2⟩,2,c,c⟩]
        for p in [1,2,3] do
          let old : List (Row Nat) := [⟨⟨2,1⟩,.principal,none,p⟩]
          let ps := allocate ls old
          for n in List.range 4 do
            for m in List.range 4 do
              let ns : List (Notice Nat) := [⟨⟨3,1⟩,⟨5,1⟩,.principal,0,n⟩,⟨⟨4,1⟩,⟨6,1⟩,.principal,1,m⟩]
              let mid := view old ⟨4,2⟩ ⟨5,1⟩ ns
              let late := view old ⟨4,2⟩ ⟨6,1⟩ ns
              let direct := reconsider ls late noneHeld ps
              let staged := follow ls late noneHeld [mid] ps
              let mut need := 0
              for k in List.range 3 do
                if mustChange ls late noneHeld ps k then need := need + 2^k
              let mut allowed := 0
              for mask in List.range 8 do
                let lock := fun k : Nat => (mask / 2^k)%2 == 1
                if check ls late lock ps then allowed := allowed + 2^mask
              IO.println s!"{printRow ps} {direct.map printRow |>.getD "x"} {staged.map printRow |>.getD "x"} {need} {allowed}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
def decode(s):return tuple(map(int,s.split(','))) if s!="x" else None
rows=iter(open(sys.argv[1]))
count=diff=joint=feasible=0
for a,b,c,p,n,m in product(range(1,4),range(1,4),range(1,4),range(1,4),range(4),range(4)):
    prev,out,staged,need,allowed=next(rows).split()
    prev,out,staged=map(decode,(prev,out,staged))
    opts={(x,y,p-x-y) for x in range(p+1) for y in range(p-x+1) if x+n<=a and y+m<=b and p-x-y<=c}
    masks={j for j in range(8) if any(all(v[k]==prev[k] for k in range(3) if j&(1<<k)) for v in opts)}
    expected=sum(1<<k for k in range(3) if opts and all(v[k]!=prev[k] for v in opts))
    assert int(need)==expected and int(allowed)==sum(1<<j for j in masks)
    for r in (out,staged):
        assert r in (opts or {None})
        if prev in opts: assert r==prev
    feasible+=bool(opts)
    diff+=out!=staged
    joint+=any((1<<i) in masks and (1<<j) in masks and ((1<<i)|(1<<j)) not in masks for i in range(3) for j in range(i))
    count+=1
assert next(rows,None) is None and count==1296 and diff>0 and joint>0
print("locks1296",count,feasible,diff,joint)
PY
