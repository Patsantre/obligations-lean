#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRobustIntegration
open Obligations Obligations.Audit.BookCoheir Obligations.Audit.BookRobust
def main : IO Unit := do
  for b in [0,30,80,120] do
    for c in [0,20,80] do
      for w in ([⟨0,100⟩,⟨0,20⟩,⟨40,40⟩,⟨75,120⟩,⟨41,40⟩] : List Window) do
        for p in [0,10,30,80] do
          let rows := if p = 0 then [] else [payment "B" p 18]
          let f := sample 20 b [⟨"C",yes 15,some c⟩] rows
          for n in [0,10,20,60,100] do
            match f.scan "RUB" with
            | .error .overdrawn => IO.println "over"
            | .error _ => IO.println "unexpected"
            | .ok l =>
              let out := match solve l w n with
                | none => "-"
                | some y => s!"{y "B"}/{y "C"}/{y loan.creditor}"
              match l.interval w with
              | none => IO.println s!"empty {out}"
              | some r => IO.println s!"{r.lo}/{r.hi} {out}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=empty=over=found=uniform=0
for b,c,(lo,hi),p in product([0,30,80,120],[0,20,80],[(0,100),(0,20),(40,40),(75,120),(41,40)],[0,10,30,80]):
 zs=list(range(lo,min(hi,100-p)+1))
 plans=[(i,j) for i in range(b-p+1) for j in range(c+1) if i+j+p<=100]
 if plans and zs:
  totals={i+j for i,j in plans}
  maxima={max(t for t in totals if t+p+z<=100) for z in zs}
  safe={(i,j) for i,j in plans if all(i+j+p+z<=100 for z in zs)}
  assert any(all(i+j==m for m in maxima) for i,j in safe)==(len(maxima)==1)
  uniform+=len(maxima)==1
 for t in [0,10,20,60,100]:
  n+=1
  got=next(results).strip()
  if not plans:
   assert got=="over",got
   over+=1
  elif not zs:
   assert got=="empty -",got
   empty+=1
  else:
   limits,steps=got.split()
   assert limits==f"{min(maxima)}/{max(maxima)}"
   options={(i,j) for i,j in safe if i+j==t}
   if not options: assert steps=="-"
   else:
    i,j,k=map(int,steps.split("/"))
    assert (i,j) in options and k==0
    found+=1
assert n==1200 and next(results,None) is None
print("robust1200",n,"empty",empty,"over",over,"found",found,"uniform files",uniform)
PY
