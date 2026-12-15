#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookInsideCase
open Obligations.Audit.BookSameData
def dayTen : View minorFile := ⟨10,500,⟨rfl,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩⟩
def requestsAt (t : View minorFile) : Batch minorFile :=
  [3,6,7].bind fun d => [0,400,500].map fun n => (t,claim d 700 true,n)
def main : IO Unit := do
  for x in requestsAt firstDay do
    for y in requestsAt nextDay do
      for z in requestsAt dayTen do
        for a in [10,25,30] do
          for b in [20,35,40] do
            IO.println (decision [x,y,z] bill [] [⟨410,a⟩,⟨420,b⟩])
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/rows"
python3 - "$tmp/rows" <<'PY'
from itertools import product
import sys
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==6561
# Enumerate the response tables on all three distinct filing signatures.
amounts=[0,400,500]
requests=list(product([3,6,7],amounts))
tables=[dict(zip([3,6,7],t)) for t in product(amounts,repeat=3)
        if 700-300<=t[0]<=500 and t[1]==500 and t[2]<=500]
# Enumerate increments from a=0..410 to the recorded total at 450.
shares={(a,a+j) for a in range(51) for j in range(11) if 0<=50-a-j<=30}
ok=conflict=bad_share=0
for row,(x,y,z,a,b) in zip(rows,product(requests,requests,requests,[10,25,30],[20,35,40])):
    group=x,y,z
    compatible=any(all(t[d]==n for d,n in group) for t in tables)
    local=all(any(t[d]==n for t in tables) for d,n in group)
    expect=compatible and (a,b) in shares
    assert row==str(expect).lower(),(x,y,z,a,b,row)
    ok+=expect
    conflict+=local and not compatible and (a,b) in shares
    bad_share+=compatible and (a,b) not in shares
print('inside6561',len(rows),'accepted',ok,'conflict',conflict,'bad_share',bad_share)
PY
