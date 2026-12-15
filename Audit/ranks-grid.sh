#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRanksTests
open Obligations.Audit.BookRanks

def rows : Array Row := Id.run do
  let mut rs := #[]
  for a in [:5] do
    for b in [:a+1] do
      for c in [:b+1] do
        for d in [:c+1] do
          if h : b ≤ a ∧ c ≤ b ∧ d ≤ c then
            rs := rs.push ⟨a,b,c,d,h.1,h.2.1,h.2.2⟩
  return rs

def main : IO Unit := do
  for face in [:9] do
    for x in rows do
      for y in rows do
        let rs := [x,y]
        if h : total Row.promised rs ≤ face then
          let p := combine face rs h
          IO.println s!"{p.claims.senior} {p.claims.junior} {p.stillToForward}"
        else IO.println "-"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
rows = [(a,b,c,d) for a,b,c,d in product(range(5),repeat=4) if a>=b>=c>=d]
count = rejected = 0
for face,x,y in product(range(9),rows,rows):
    free, senior, juniors, reserve = face, face, 0, 0
    expected = '-'
    for opening,paid,share,sent in (x,y):
        if share>free:
            rejected += 1
            break
        free -= share
        reserve += share
        juniors += opening-paid
        for _ in range(sent):
            senior -= 1
            reserve -= 1
            juniors += 1
    else:
        expected = f'{senior} {juniors} {reserve}'
        if senior + juniors + x[1] + y[1] != face + x[0] + y[0]:
            raise ValueError((face,x,y))
    actual = next(results)
    if actual != expected:
        raise ValueError((face,x,y,actual,expected))
    count += 1
if next(results,None) is not None or count != 44100:
    raise ValueError(count)
print("Проверено наборов",count,"из них с превышением общего лимита",rejected)
PY
