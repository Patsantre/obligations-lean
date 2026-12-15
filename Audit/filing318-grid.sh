#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFilingDeadline
open Obligations.IndependentGuarantee Obligations.IndependentGuarantee.Presentation Obligations.Audit.BookFiling

def docs (bits : Nat) : List (Annex String) :=
  ((List.range 3).filter (fun i => bits / 2^i % 2 == 1)).map fun i =>
    {kind := if i == 0 then "event" else toString i,form := .copy,
     stated := if i == 0 then [base.ground] else []}

def code : Except Presentation.Issue (Record String) → Nat
 | .ok (.assembled t) => if t.sent.day = 12 then 0 else 1
 | .ok (.defective .ground) => 2
 | .ok (.defective (.missing k)) => if k == "1" then 3 else 4
 | .error .supplementScope => 5
 | _ => 99

def main : IO Unit := do
  for i in [:8] do
    for j in [:8] do
      for b in [false,true] do
        for rel in [false,true] do
          for mode in [Supplements.together,.linked,.unresolved] do
            for n in [:4] do
              let p : Policy String := {supplements := mode,required := ((List.range 2).filter (fun k => n / 2^k % 2 == 1)).map (fun k => {kind := toString (k+1)})}
              let plus := {extra with annexes := docs j, demand := if rel then base.main.demand else "другой"}
              let raw := {base with main := {base.main with annexes := docs i}, bodyStates := if b then [base.ground] else [], additions := [plus]}
              IO.println (code (raw.inspect p cut))
  for d in [:5] do
    for t in [:5] do
      for l in [:5] do
        for cap in [:6] do
          let p : Policy String := {lastOrdinal := if cap == 0 then none else some (cap-1)}
          IO.println (if p.withinDeadline l ⟨d,t⟩ then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
cases=corrected=0
for i,j,b,rel,mode,n in product(range(8),range(8),range(2),range(2),range(3),range(4)):
    required=(n<<1)|1
    main=i|b
    def missing(have):
        absent=required&~have
        return (absent&-absent).bit_length()+1 if absent else 0
    alone=missing(main)
    joined=missing(main|(j if rel else 0))
    if mode==0 or not alone: expected=alone
    elif joined: expected=joined
    elif mode==1: expected=1
    else: expected=5
    corrected+=int(mode==2 and joined and joined!=alone)
    cases+=1
    assert int(next(results))==expected,(i,j,b,rel,mode,n,expected)
for d,t,l,cap in product(range(5),range(5),range(5),range(6)):
    assert int(next(results))==((d,t)<=(l,cap-1 if cap else 999))
assert not list(results)
print(cases,"filings,",corrected,"corrected objections, 750 deadlines")
PY
