#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookJointBasisTests
open Obligations.PluralObligation Obligations.Audit.BookJointBasis

def bit (n i : Nat) : Fact :=
  match n / 3^i % 3 with
  | 0 => none
  | 1 => some false
  | _ => some true

def sideAt (n i : Nat) : Side Fact :=
  ⟨bit n i,bit n (i+1),bit n (i+2),bit n (i+3)⟩

def main : IO Unit := do
  for n in [:19683] do
    let q : File Fact := ⟨bit n 0,sideAt n 1,sideAt n 5⟩
    let mut mask := 0
    for a in [Regime.several,.solidary] do
      for b in [Regime.several,.solidary] do
        mask := mask*2 + if result (candidate q a b) = (a,b) then 1 else 0
    IO.println mask
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out"
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
from collections import Counter
found=Counter()
data=iter(map(int,open(sys.argv[1])))
for pattern in product((None,False,True),repeat=9):
    choices=[(0,1) if x is None else (x,) for x in reversed(pattern)]
    expected=0
    for w,l,c,t,e,L,C,T,E in product(*choices):
        a=w or l or c or (t and not e)
        b=w or L or C or (T and not E)
        expected |= 8 >> (2*a+b)
    got=next(data)
    assert got==expected,(pattern,expected,got)
    found[got.bit_count()]+=1
assert next(data,None) is None
print('patterns',sum(found.values()),'outcome counts',sorted(found.items()))
PY
