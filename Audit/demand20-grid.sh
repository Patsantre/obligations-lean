#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDemandTests
open Obligations.PluralObligation
open Obligations.Audit.BookDemand

def event (n : Nat) : Account.ExternalEvent 3 :=
  match n with
  | 0 => .demand 0 0
  | 1 => .demand 0 1
  | 2 => .demand 1 2
  | 3 => .demand 2 4
  | 4 => .judgment 0 4
  | 5 => .satisfied 0 1
  | 6 => .satisfied 1 2
  | 7 => .satisfied 2 4
  | _ => .satisfied 1 0

def main : IO Unit := do
  for size in [:5] do
    for code in [:9^size] do
      let es := (List.range size).map fun i => event (code / 9^i % 9)
      let a : Ledger 3 4 := Account.start .solidaryDebtors
      IO.println s!"{need es} {cash es} {peak es} {(replay a es).remaining}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out"
python3 - "$tmp/out" <<'PY'
from itertools import product, permutations
from functools import lru_cache
import sys
results=iter(open(sys.argv[1]))
def threshold(seq):
    # Direct balance simulation, no recurrence for the minimum.
    for face in range(17):
        left=face
        for e in seq:
            if 1<=e<=3 and left<2**(e-1): break
            if 5<=e<=7: left-=2**(e-5)
            if left<0: break
        else: return face
    raise AssertionError(seq)
@lru_cache(None)
def limits(key):
    values=[threshold(p) for p in set(permutations(key))]
    return min(values),max(values)
count=changed=0
for size in range(5):
    for digits in product(range(9),repeat=size):
        seq=digits[::-1]
        k,c,p,r=map(int,next(results).split())
        paid=sum(2**(e-5) for e in seq if 5<=e<=7)
        assert k==threshold(seq) and c==paid and r==max(0,4-paid),seq
        lo,hi=limits(tuple(sorted(seq)))
        assert (lo,hi)==(max(c,p),c+p),seq
        count+=1
        changed+=int(0 not in seq and lo<=4<hi)
assert next(results,None) is None
print('sequences',count,'multisets',limits.cache_info().currsize,'order-sensitive at face 4',changed)
PY
