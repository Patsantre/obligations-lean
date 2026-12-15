#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookHellyConflict
open Obligations.Audit Obligations.Audit.BookHelly
def b (i : Nat) : Bounds :=
  ⟨12 + i%3, [16,39,28,12].get! (i%4), i%5, [30,10,17,4].get! (i/4)⟩
def extra (i x y : Nat) := decide (15 + (i*13)%32 ≤ x+y)
def render (o : Option (Nat × Nat × Nat)) :=
  match o with
  | none => "-"
  | some (i,j,k) => s!"{i},{j},{k}"
def main : IO Unit := do
  for i in List.range 16 do
    for j in List.range 16 do
      for k in List.range 16 do
        let v := peak b i [j,k]
        let p := check b extra i [j] && check b extra i [k] && check b extra j [k]
        let ok := check b extra i [j,k]
        let rect := check b (fun _ _ _ => true) i [j,k]
        IO.println s!"{v.1.getD 0} {v.2.getD 0} {rect} {p} {ok} {render (conflict b extra i [j,k])}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
values=set(product(range(12,40),range(31)))
def allowed(i,x,y):
    return 12+i%3<=x<=[16,39,28,12][i%4] and i%5<=y<=[30,10,17,4][i//4]
rect=[{(x,y) for x,y in values if allowed(i,x,y)} for i in range(16)]
both=[{(x,y) for x,y in rect[i] if x+y>=15+i*13%32} for i in range(16)]
rows=iter(open(sys.argv[1]))
accepted=triple=rects=0
for i,j,k in product(range(16),repeat=3):
    a,b,c,d,e,f=next(rows).split()
    subset=rect[i]&rect[j]&rect[k]
    paired=bool(both[i]&both[j] and both[i]&both[k] and both[j]&both[k])
    hit=both[i]&both[j]&both[k]
    assert bool(subset)==bool(rect[i]&rect[j] and rect[i]&rect[k] and rect[j]&rect[k])
    assert [c,d,e]==[str(x).lower() for x in (bool(subset),paired,bool(hit))]
    if hit:
        accepted+=1
        assert f=='-' and (int(a),int(b))==max(hit)
    else:
        ids=list(map(int,f.split(',')))
        assert len(ids)==3 and set(ids)<={i,j,k}
        assert not set.intersection(*(both[x] for x in ids))
        triple+=paired
    rects+=bool(subset)
assert next(rows,None) is None and 0<triple and 0<accepted<rects<4096
print('helly4096 4096',accepted,'accepted',triple,'pairwise only',rects,'rectangular')
PY
