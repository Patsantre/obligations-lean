#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPayersLinked
open Obligations.Audit Obligations.Audit.BookPayers Obligations.IndependentGuarantee.Variation
def main : IO Unit := do
  for a in List.range 3 do
    for b in List.range 3 do
      for c in List.range 3 do
        for p in List.range 3 do
          for s in List.range 3 do
            for n in List.range 3 do
              let ls : List (RecoveryLine Nat) :=
                [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩,⟨⟨1,2⟩,2,c,c⟩,⟨⟨3,0⟩,0,1,1⟩,⟨⟨3,1⟩,1,1,1⟩]
              let r : Reimbursement Nat := ⟨⟨2,1⟩,.principal,none,p⟩
              let q : Reimbursement Nat := ⟨⟨3,1⟩,.surety,none,s⟩
              let cs := [q,⟨⟨4,1⟩,.principal,some 0,n⟩,r]
              let actual := match creditedCapital ls.reverse cs with
                | .ok v => toString v
                | .error .repaymentAllocation => "x"
                | _ => "other"
              let mut mask := 0
              for x in List.range 3 do
                for y in List.range 3 do
                  if inspect ls cs 0 [(r,x),(q,y)] then mask := mask + 2^(3*x+y)
              IO.println s!"{actual} {mask}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
def divide(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]
rows=iter(open(sys.argv[1]))
passed=early=checked=0
for a,b,c,p,s,n in product(range(3),repeat=6):
    opts=set()
    final=set()
    for r,q in product(divide(p),divide(s)):
        total=[r[0]+q[0]+n,r[1]+q[1],r[2]+q[2]]
        if any(x>y for x,y in zip(total,(a+1,b+1,c))):continue
        final.add((r[0],q[0]))
        if r[0]<=a and r[1]<=b and r[2]<=c:opts.add((r[0],q[0]))
    got=next(rows).split()
    expected=[str(p+s+n) if opts else "x",str(sum(2**(3*x+y) for x,y in opts))]
    assert got==expected,((a,b,c,p,s,n),got,expected)
    checked+=9
    passed+=len(opts)
    early+=len(final-opts)
assert next(rows,None) is None and checked==6561
print("dated6561",checked,passed,early)
PY
