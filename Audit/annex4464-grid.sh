#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAnnexAuthor
open Obligations.Audit.BookAnnex
open Obligations.Audit.BookExpenseLink (split)
def causes : List Cause := [.demand,.document,.other,.unknown]
def main : IO Unit := do
  for n in List.range 31 do
    let d := Int.ofNat n
    for g in [Ground.demand,.document,.both] do
      for a in causes do
        for b in causes do
          for (x,y) in [(0,7),(3,0),(3,7)] do
            let val := compute g (some (split d)) x y (reason a) (reason b)
            let ok := fun u v => [true,false].all fun date =>
              check .author date d 0 [] g x y a b u v [] &&
              !check .author date d 0 [] g x y a b (u+1) v [] &&
              !check .author date d 0 [] g x y a b u (v+1) [] &&
              !check .author date d 9 [] g x y a b u v [] &&
              check .hypotheticalOrder date d 9 [] g x y a b u v []
            match val with
            | .ok (s,some 30,u,v) => IO.println s!"{s.bank} {s.principal} {s.surety} {u} {v} {ok u v}"
            | .error .lossCause =>
              let denied := [true,false].all fun date =>
                !check .author date d 0 [] g x y a b n (50-n) []
              IO.println s!"gap {denied}"
            | _ => throw (IO.userError "unexpected assessment")

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys

lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==4464,len(lines)
gap=0
for line,(d,g,a,b,(x,y)) in zip(lines,product(range(31),range(3),range(4),range(4),[(0,7),(3,0),(3,7)])):
    if (a==3 and x) or (b==3 and y):
        gap+=1
        expect='gap true'
    else:
        def extra(c,n):
            return n if c in (0,1) and g in (2,c) else 0
        u=d+extra(a,x)
        v=50-d+extra(b,y)
        expect=f'{d} {50-d} 0 {u} {v} true'
    assert line==expect,(d,g,a,b,x,y,line,expect)
print('annex4464',len(lines),'awards',len(lines)-gap,'cause_unresolved',gap)
PY
