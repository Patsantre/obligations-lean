#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCessionPapersTests
open Obligations.Audit.BookCessionPapers
def main : IO Unit := do
  for a in [false,true] do
    for b in [false,true] do
      for p in [1,2000,4999,9998] do
        for q in [1,10000-p] do
          for m in [:6] do
            for d in [8:13] do
              match run a b p q m d with
              | .ok xs => IO.println xs
              | .error _ => throw (IO.userError "unexpected")
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for a,b,p in product(range(2),range(2),[1,2000,4999,9998]):
    for q,m,d in product([1,10000-p],range(6),range(8,13)):
        doc=int(m!=0 or d<10)
        info=int(d<9)
        expected=[10000-p,10000-p-q*(d>=11),1,2-b-a*(d>=10),1,doc+info,doc+2*info]
        got=json.loads(next(results))
        assert got==expected,(a,b,p,q,m,d,got,expected)
        count+=1
assert not list(results)
print('papers404',count)
PY
