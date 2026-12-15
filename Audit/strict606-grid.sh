#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookStrictTests
open Obligations.Audit.BookStrict
def main : IO Unit := do
  for n in [1:6] do
    for m in [1:6] do
      for cap in [:6] do
        for k in [:3] do
          let x := file n m cap ⟨10,k⟩
          for i in [:4] do
            for j in [i:4] do
              let a := some (Obligations.Surety.Moment.mk 10 i)
              let b := some (Obligations.Surety.Moment.mk 10 j)
              for e in [strict x a,recorded x .inclusive322 a,recorded x .plenum54 a,
                  review x ⟨b,a⟩ (clean ..)] do
                match amount e with
                | .ok v => IO.println v
                | .error (.notice .delivery) => IO.println "?"
                | _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
total=gaps=diff=0
for n,m,c,k,i in product(range(1,6),range(1,6),range(6),range(3),range(4)):
    for j in range(i,4):
        t=len(list(zip(range(n),range(m),range(c))))
        outcomes={t if k<notification else 0 for notification in range(i,j+1)}
        expected=[str(t if k<i else 0),str(t if k<=i else 0),str(t if k<=i else 0),str(next(iter(outcomes))) if len(outcomes)==1 else '?']
        actual=[next(results).strip() for _ in range(4)]
        assert actual==expected,(n,m,c,k,i,j,actual,expected)
        total+=1
        gaps+=len(outcomes)>1
        diff+=actual[0]!=actual[1]
assert not list(results)
print(total,'setoffs',gaps,'uncertain',diff,'reading differences')
PY
