#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevokeCutsComplete
open Obligations Obligations.Audit IndependentGuarantee BookRevokeCuts

def main : IO Unit := do
  for p in [false,true] do
    for i in [:3] do
      let m := match i with
        | 0 => Medium.oral
        | 1 => .paper
        | _ => .electronic
      for a in [false,true] do
        for x in [:32] do
          for n in [0,1,5,15,17,20,25,30] do
            for k in [:5] do
              let v := code (ask p m a x n k)
              IO.println s!"{p.toNat} {i} {a.toNat} {x} {n} {k} {v}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
paid=collision=withdrawn=masked=0
for args in itertools.product(range(2),range(3),range(2),range(32),(0,1,5,15,17,20,25,30),range(5)):
    p,m,a,x,n,k=args
    base=min(n,max(25-x,0))
    revoke=(14,2) if a else (13,2)
    v=base
    if p and m:
        if revoke==(14,k):
            collision+=1
            v=100
        if revoke<(14,k):
            withdrawn+=1
            masked+=base==0
            v=0
    paid+=0<v<100
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+(v,),(args,actual,v)
assert next(rows,None) is None
print('revokecuts',15360,paid,collision,withdrawn,masked)
PY
