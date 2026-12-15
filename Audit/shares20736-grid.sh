#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookShareHistory
open Obligations.Audit.BookShareHistory
def bands : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(0,1),(1,2),(2,3),(0,3),(2,1)]
def rows : List Row := (List.range 4).bind fun n => (List.range 4).bind fun r =>
  bands.map fun b => ⟨n,r,b.1,b.2⟩
def main : IO Unit := do
  for x in rows do
    for y in rows do
      let xs := [x,y]
      if check 3 xs then
        let vs := (List.range 16).map fun k => floorAt 3 xs (k/4) (k%4)
        let opts := (List.range 4).filter fun v => check 3 (⟨2,2,v,v⟩::xs)
        IO.println s!"{vs};{opts}"
      else IO.println "x"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out"
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys,json
# Generate every table directly from unit increments and boundary values.
def extend(t):
    if len(t)==16:
        yield t
        return
    n,r=divmod(len(t),4)
    for v in range(4):
        if r==0 and v!=0 or r==3 and v!=n: continue
        if r and v-t[-1] not in (0,1): continue
        if n and v-t[-4] not in (0,1): continue
        yield from extend(t+[v])
tables=list(extend([]))
bands=[(0,0),(1,1),(2,2),(3,3),(0,1),(1,2),(2,3),(0,3),(2,1)]
rows=[(i,l,h) for i in range(16) for l,h in bands]
def matches(t,x):
    i,l,h=x
    return l<=t[i]<=h
lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==len(rows)**2==20736
ok=gap=clash=0
for line,(x,y) in zip(lines,product(rows,repeat=2)):
    cases=[t for t in tables if matches(t,x) and matches(t,y)]
    if not cases:
        assert line=='x',(x,y,line)
        clash+=all(any(matches(t,z) for t in tables) for z in (x,y))
        continue
    ok+=1
    floor,opts=map(json.loads,line.split(';'))
    assert floor in cases and floor==list(map(min,zip(*cases)))
    assert opts==sorted({t[10] for t in cases})
    gap+=len(opts)>1
print('shares20736',len(lines),'tables',len(tables),'valid',ok,'open',gap,'clashes',clash)
PY
