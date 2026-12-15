#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEliminateIntegration
open Obligations.Audit.BookEliminate Obligations.Audit.ParagraphFields
abbrev Entry := Report Nat (fun _ => Nat)
def link (i j mask : Nat) : List Entry :=
  ((List.range 4).filter (fun k => mask.testBit k)).map fun k t =>
    if t = i then some (k / 2) else if t = j then some (k % 2) else none
def main : IO Unit := do
  let ks := [0,1,2]
  for a in List.range 16 do
    for b in List.range 16 do
      for c in List.range 16 do
        let r := link 0 1 a
        let rs := [link 1 2 b,link 2 0 c]
        let rows := r::rs
        let branch := guard (compatible (V := fun _ => Nat) ks) r rs
        IO.println s!"{inspect ks rows} {inspect ks rows.reverse} {inspect [0,1] rows} {branch}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from collections import Counter
counts=Counter()
def holds(mask,x,y):return bool(mask & (1<<(2*x+y)))
def pair(a,b):return any(holds(a,x,y) and holds(b,y,z) for x,y,z in product(range(2),repeat=3))
for a,b,c in product(range(16),repeat=3):
 vals=next(results).strip().split()
 assert len(vals)==4 and set(vals)<={'true','false'}
 hit,rev,partial,gate=(v=='true' for v in vals)
 want=any(holds(a,x,y) and holds(b,y,z) and holds(c,z,x) for x,y,z in product(range(2),repeat=3))
 less=any(holds(a,x,y) and holds(b,y,z) and holds(c,t,x) for x,y,z,t in product(range(2),repeat=4))
 assert hit==rev==want and less==partial,(a,b,c,vals)
 counts['pass' if hit else 'fail']+=1
 counts['guard' if gate else 'branch']+=1
 if not hit and partial:counts['missing_field']+=1
 if not hit and pair(a,b) and pair(b,c) and pair(c,a):counts['pairs_only']+=1
assert counts['pass']+counts['fail']==4096 and next(results,None) is None
assert all(counts[k]>0 for k in ('pass','fail','guard','branch','missing_field','pairs_only'))
print('eliminate4096',4096,dict(counts))
PY
