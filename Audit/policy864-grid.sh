#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimPolicyModel
open Obligations Obligations.Audit BookClaimSetoff
def options : List (Option Bool) := [none,some false,some true]
def main : IO Unit := do
  for k in [1,2,37,2^80+1] do
    for z in [0,k,29*k-1,29*k] do
      for s in [Timing.basis,.maturity] do
        for a in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
          for law in options do
            for pact in options do
              let i : BookClaimBookModel.Input := ⟨k,z,s,law,pact⟩
              match BookClaimBookCheck.readBack k z s law pact a with
              | none => IO.println "?"
              | some (n,ok) =>
                unless ok && n == BookClaimPolicyModel.target i a do
                  throw (IO.userError "target or book")
                IO.println n
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=missing=0
for k in (1,2,37,2**80+1):
    for z,s,a in product((0,k,29*k-1,29*k),range(2),range(3)):
        cases={p:next(rows) for p in product((None,False,True),repeat=2)}
        for (law,pact),got in cases.items():
            complete={str(k if (a==2 or (a==1 and s==0)) and not l and not p else 0)
                      for l,p in product((True,False),repeat=2)
                      if law in (None,l) and pact in (None,p)}
            assert got==(next(iter(complete)) if len(complete)==1 else '?'),(cases,law,pact)
            n+=1
            missing+=got=='?'
assert next(rows,None) is None and (n,missing)==(864,144)
print('policy864',n,missing)
PY
