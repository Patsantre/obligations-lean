#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLettersTests
open Obligations.ClaimTransfer
def link (i v : Nat) : LinkReport Nat Nat :=
  ⟨i,i,v%2==1,v/2%2==1,v/4%2==1,v/8%2==1⟩
def main : IO Unit := do
  for a in [:16] do
    for b in [:16] do
      for c in [:16] do
        let r := [link 1 a,link 2 b,link 3 c].foldl Review.read {advice := {notifiedPayee := 0}}
        IO.println (r.advice.notifiedPayee :: r.advice.mayAlsoPay.getD 9 :: r.advice.missing)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for codes in product(range(16),repeat=3):
    notices=[0]+[i for i,v in enumerate(codes,1) if v&1]
    end=notices[-1]
    gaps=[i for i,v in enumerate(codes[:end],1) if v&2 and not v&4]
    prior=notices[-2] if gaps and codes[end-1]&8 else 9
    assert json.loads(next(results))==[end,prior]+gaps
assert not list(results)
print('4096 report chains')
PY
