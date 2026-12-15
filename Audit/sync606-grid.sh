#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSyncCourt
open Obligations Obligations.Audit BookSync
def main : IO Unit := do
  for n in [12,15,16,39] do
    for lock in [false,true] do
      for amount in [none,some 0,some 15,some 17,some 25,some 30] do
        let zs := fun i : Unit => {filing n i with difference := amount}
        for value in [14:27] do
          let d := Int.ofNat value
          let old := BookPositive.checkLedger zs (freeze lock) key file history d [()]
          let ok := BookSync.check zs (freeze lock) key file history d [()]
          let why := match locate zs (freeze lock) d [()] with
            | none => "clear"
            | some (_, .award (some left) (some right)) => s!"court {left} {right}"
            | some (_, .bank left right) => s!"bank {left} {right}"
            | _ => "unexpected"
          IO.println s!"{old} {ok} {why}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=passed=prior=court=bank=0
for wish,lock,amount,d in product([12,15,16,39],range(2),[None,0,15,17,25,30],range(14,27)):
    old=15<=d<=25
    c=lock and wish!=16
    b=amount is not None and d!=amount
    ok=old and not (c or b)
    why=f'court 16 {wish}' if c else f'bank {d} {amount}' if b else 'clear'
    actual=next(results).strip()
    assert actual==f'{str(old).lower()} {str(ok).lower()} {why}',(wish,lock,amount,d,actual,why)
    n+=1
    passed+=ok
    prior+=old
    court+=bool(old and c)
    bank+=bool(old and not c and b)
assert next(results,None) is None
print('sync606',n,'prior',prior,'passed',passed,'court',court,'bank',bank)
PY
