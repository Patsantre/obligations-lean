#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCoheirIntegration
open Obligations Obligations.Audit.BookCoheir
def showRange : Option Window → String
  | none => "-"
  | some w => s!"{w.lo}/{w.hi}"
def main : IO Unit := do
  for a in [0,20,70,150] do
    for b in [0,30,60,150] do
      for c in [0,35,150] do
        for p in [0,10,40,110] do
          for e in [0,5,20,70,120] do
            let rs := if p = 0 then [] else [payment "B" p 18]
            match (sample a b [⟨"C",yes 15,some c⟩] rs e).scan "RUB" with
            | .error .overdrawn => IO.println "over"
            | .error _ => IO.println "unexpected"
            | .ok l =>
              let f := fun w => showRange (l.interval w)
              let r := after l.b 0 (paid l.rows)
              IO.println s!"{f (unknown l.b)} {f (capped l.b)} {f (fixed 75)} {r.individual 0 "B"} {r.individual 0 "C"}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=over=conflict=0
for a,b,c,p,e in product([0,20,70,150],[0,30,60,150],[0,35,150],[0,10,40,110],[0,5,20,70,120]):
 n+=1
 actual=next(results).strip()
 if p+e>b or p>100:
  want="over"
  over+=1
 else:
  totals={x+y for x in range(b-p-e+1) for y in range(c+1) if p+x+y<=100}
  def interval(zs):
   opts={max(t for t in totals if t+z+p<=100) for z in zs if p+z<=100}
   if not opts:return "-"
   assert opts==set(range(min(opts),max(opts)+1))
   return f"{min(opts)}/{max(opts)}"
  fixed=interval([75])
  conflict+=fixed=="-"
  want=f"{interval(range(101))} {interval(range(a+1))} {fixed} {min(b-p-e,100-p)} {min(c,100-p)}"
 assert actual==want,(a,b,c,p,e,actual,want)
assert n==960 and next(results,None) is None
print("coheir960",n,"overdrawn",over,"incompatible",conflict)
PY
