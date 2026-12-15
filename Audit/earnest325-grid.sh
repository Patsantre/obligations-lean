#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarnestTests
open Obligations.EarnestMoney Obligations.Audit.BookEarnest

def main : IO Unit := do
  for i in [:256] do
    let xs := (List.range 4).map fun j =>
      let code := i / 4^j % 4
      ask (2*j+2) (if code%2==1 then .earnest else .advance) (code>=2)
    IO.println (if check price xs then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
states=set()
for w,d,r,s in product(range(10),range(10),range(3),range(3)):
    obs=0
    for j in range(4):
        t=2*j+2
        e=s if d<=t else r if w<=t else 0
        obs+=4**j*(2*(w<=t)+(e==2))
    states.add(obs)
for i in range(256):
    assert int(next(results))==(i in states)
assert not list(results)
print("256 histories,",len(states),"consistent")
PY
