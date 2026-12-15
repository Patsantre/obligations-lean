#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDispatchTests
open Obligations.IndependentGuarantee Obligations.IndependentGuarantee.Commencement Obligations.Audit.BookDispatch

def main : IO Unit := do
  for i in [:4096] do
    let mut entries : List (Entry String String) := []
    for j in [:4] do
      let x := i / 8^j % 8
      let a := if x == 0 then Action.prepared else if x == 1 then .handedOver else .dispatched
      let e : Entry String String :=
        ⟨if x == 2 then "x" else "g",if x == 3 then "x" else "B",
          if x == 4 then "x" else if x == 5 then "P" else "F",⟨14,(j*3)%4⟩,a,x != 6⟩
      entries := e :: entries
    let h : History String String := {entries := entries,completeThrough := some (.endOfDay 14)}
    for k in [:4] do
      match h.release "g" ⟨"B","F","P"⟩ (.atMoment ⟨14,k⟩) with
      | .ok none => IO.println 0
      | .ok (some m) => IO.println (m.withinDay+1)
      | _ => throw (IO.userError "incomplete")
  for d in [:3] do
    for e in [:3] do
      for x in [:6] do
        for y in [:6] do
          let pos := fun n : Nat => if n == 0 then none else some (n-1)
          match strict ⟨d,pos x⟩ ⟨e,pos y⟩ with
          | .ok b => IO.println (if b then 1 else 0)
          | .error .orderUnknown => IO.println 2
          | _ => throw (IO.userError "unexpected error")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
for i,k in product(range(4096),range(4)):
    times=[3*j%4 for j in range(4) if i//8**j%8 in (1,5,7) and 3*j%4<=k]
    assert int(next(results))==min(times,default=-1)+1
for d,e,x,y in product(range(3),range(3),range(6),range(6)):
    values={(d,i)<=(e,j) for i in ([x-1] if x else range(6)) for j in ([y-1] if y else range(6))}
    assert int(next(results))==(2 if len(values)>1 else int(values.pop()))
assert not list(results)
print("16384 histories and cutoffs, 324 partial timestamps OK")
PY
