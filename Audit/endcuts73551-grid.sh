#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEndCutsComplete
open Obligations Obligations.Audit BookEndCuts
def main : IO Unit := do
  for j in [:111] do
    IO.println (BookPaper.residual papers j)
  for n in [199:352] do
    for m in [0,1,200,n-1,n,n+1] do
      for x in [8,10] do
        for y in [8,10] do
          for v in [7:12] do
            for reg in [false,true] do
              for div in [false,true] do
                let whole := (BookExtents.units n 0 m div).toOption == some m
                let d := (BookAccord.finish x y reg).getD 999
                IO.println s!"{if whole then 1 else 0} {d} {if accept n m x y v reg div then 1 else 0}"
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
possible={225+j for j in range(101)}
for j in range(111):
    same(225+min(j,100))
for n in range(199,352):
    for m,x,y,v,r,d in itertools.product([0,1,200,n-1,n,n+1],[8,10],[8,10],range(7,12),[False,True],[False,True]):
        size=m in range(n+1) if d else m==n
        day=max(x,y) if r else x
        same(int(size),day,int(n in possible and size and day<=v))
assert next(rows,None) is None and count==73551
print("endcuts",count)
PY
