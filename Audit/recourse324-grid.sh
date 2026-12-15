#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRecourseTests
open Obligations.IndependentGuarantee.Cover Obligations.Audit.BookRecourse
def main : IO Unit := do
  for proper in [Share.none,.upTo 2,.full] do
    for p in [:6] do
      for c in [:6] do
        for a in [:7] do
          for y in [:7] do
            for z in [:7] do
              let rows : List Line := [⟨p,c,a,y⟩,⟨5,1,2,z⟩]
              let n := lower proper rows
              IO.println (if check proper rows n then 1+2*n+(if check proper rows (n+1) then 1 else 0) else 0)
  for n in [:102] do
    match account n with
    | .error .refund => IO.println 9999
    | .ok b => IO.println (b.due+100*excess b)
    | _ => throw (IO.userError "unexpected status")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
count=amb=0
for how,p,c,a,y,z in product([0,2,100],range(6),range(6),range(7),range(7),range(7)):
    def paid(n,p,c,a):
        keep=set(range(min(c,p,how)))
        extra=set(range(c,min(p,c+n)))|set(range(c,min(a,p)))
        return len(keep|extra)
    allowed=[n for n in range(8) if paid(n,p,c,a)==y and paid(n,5,1,2)==z]
    count+=1
    amb+=len(allowed)>1
    assert int(next(results))==(1+2*allowed[0]+(len(allowed)>1) if allowed else 0)
for n in range(102):
    assert int(next(results))==(9999 if n>100 else max(0,40-n)+100*max(0,n-40))
assert not list(results)
print(count,"pairs,",amb,"nonunique limits, 102 repayments")
PY
