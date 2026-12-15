#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPayersOriginal
open Obligations.Audit Obligations.Audit.BookPayers Obligations.IndependentGuarantee.Variation
def describe (book : Recovery String Nat) : String := Id.run do
  let mut out := ""
  for i in List.range 3 do
    match source book i with
    | .ok (p,s) => out := out ++ s!" {p},{s}"
    | .error .reimbursement => out := out ++ " x"
    | _ => out := out ++ "other"
  return out
def main : IO Unit := do
  for a in List.range 4 do
    for b in List.range 4 do
      for c in List.range 4 do
        for p in List.range 5 do
          for s in List.range 5 do
            for n in List.range 5 do
              let xs : List (RecoveryLine Nat) := [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩,⟨⟨1,2⟩,2,c,c⟩]
              let mut line := ""
              for later in [false,true] do
                let rs : List (Reimbursement Nat) := [⟨⟨2,1⟩,.principal,none,p⟩,
                  ⟨⟨2,1⟩,.surety,none,s⟩,⟨⟨if later then 3 else 2,1⟩,.principal,some 0,n⟩]
                let book : Recovery String Nat := {regular := a+b+c,bySeparatePermission := 0, repaid := p+s+n,onPrincipal := none,outlays := xs,returns := rs}
                line := line ++ describe book ++ describe {book with returns := rs.reverse}
              IO.println line
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
def divide(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]
rows=iter(open(sys.argv[1]))
sameday=delayed=checked=0
for a,b,c,p,s,n in product(range(4),range(4),range(4),range(5),range(5),range(5)):
    initial=[]
    final=[]
    for r,q in product(divide(p),divide(s)):
        if any(x+y>z for x,y,z in zip(r,q,(a,b,c))):continue
        initial.append((r,q))
        if r[0]+q[0]+n<=a:final.append((r,q))
    expect=['x']*3
    if len(final)==1:
        r,q=final[0]
        expect=[f"{r[i]+(n if i==0 else 0)},{q[i]}" for i in range(3)]
    after=expect if len(initial)==1 else ['x']*3
    got=next(rows).split()
    assert got==expect*2+after*2,((a,b,c,p,s,n),got,expect,after)
    checked+=1
    sameday+=len(final)==1
    delayed+=len(final)==1 and len(initial)>1
assert next(rows,None) is None and checked==8000
print("timing8000",checked,sameday,delayed)
PY
