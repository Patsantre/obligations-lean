#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFaultCutsComplete
open Obligations Obligations.Audit BookFaultCuts
def main : IO Unit := do
  let states := [none,some false,some true]
  for a in states do
    for b in states do
      for c in states do
        for r in states do
          IO.println s!"{staff a b c} {contractor r}"
          for x in [199:352] do
            for j in [2099:2102] do
              IO.println (if accept a b c r (x+j) x then 1 else 0)
  for n in [2200:2501] do
    for b in [false,true] do
      for c in [false,true] do
        let (x,y) := (assessAt b c n 2100).toOption.getD (999,999)
        IO.println s!"{x} {y}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=0
def same(*v):
    global count
    count+=1
    real=next(rows).strip()
    assert real==' '.join(map(str,v)),(count,v,real)
for a,b,c,r in itertools.product([None,False,True],repeat=4):
    facts=[a,b,c]
    staff=0 if False in facts else 4 if None in facts else 10
    contractor=5 if r is None else 30 if r else 10
    same(staff,contractor)
    for x in range(199,352):
        for j in range(2099,2102):
            same(int(staff==contractor==10 and x in range(200,351) and j==2100))
for n in range(2200,2501):
    for b,c in itertools.product([False,True],repeat=2):
        same(*((2600-n,n-2100) if b or not c else (0,0)))
assert next(rows,None) is None and count==38464
print("faultcuts",count)
PY
