#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCapTests
open Obligations.Audit.BookCap
def main : IO Unit := do
  for i in [:6] do
    for d in [:6] do
      for k in [:3] do
        for room in [:10] do
          for held in [:8] do
            for kind in [Obligations.IndependentGuarantee.GuarantorLiability.Conduct.absenceOfIntentProved,
                         .intentional,.unresolved,.absenceNotProvedInCourt] do
              match result ⟨i,d,k⟩ (some held) (.additional room) kind with
              | .ok n => IO.println n
              | .error .limit => IO.println 99
              | _ => throw (IO.userError "unexpected result")
  for i in [:6] do
    for j in [:6] do
      for k in [:6] do
        for room in [:15] do
          let x : Line := ⟨i,0,0⟩
          let rest : List Line := [⟨j,0,0⟩,⟨k,0,0⟩]
          IO.println ([min room (gross x+demand rest)-demand rest,min room (gross x)] ++
            (assign room (x::rest)).map Allocation.amount)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for i,d,k,room,held,c in product(range(6),range(6),range(3),range(10),range(8),range(4)):
    gross=i+max(0,d-i)+k
    avail=max(0,room-held)
    expected=min(avail,gross) if c==0 else (99 if c==2 and avail<gross else gross)
    assert int(next(results))==expected
for i,j,k,room in product(range(6),range(6),range(6),range(15)):
    lo,hi,*given=json.loads(next(results))
    opts=[xs for xs in product(range(i+1),range(j+1),range(k+1))
          if all(x==min(g,max(0,room-sum(xs)+x)) for x,g in zip(xs,(i,j,k)))]
    assert tuple(given) in opts
    assert {xs[0] for xs in opts}==set(range(lo,hi+1))
assert not list(results)
print("34560 settlements and 3240 shared limits OK")
PY
