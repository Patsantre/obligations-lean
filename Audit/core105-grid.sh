#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCoreTests
open Obligations.Audit.BookCore
def main : IO Unit := do
  for a in [:8] do
    for b in [:8] do
      for c in [:8] do
        for d in [:8] do
          IO.println (trial a b c d)
  for (a,b,c,d) in [(3,5,6,7),(3,5,6,1),(3,5,7,1),(0,7,7,7)] do
    let answer := locate [()] (sample a b c d)
    IO.println ((answer.getD []).map fun q => q.2.val + 1)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json

numbers=[5,12,20,22]
def possible(xs):
    return any(all(m & bit for m in xs) for bit in (1,2,4))
def check(data):
    result=json.loads(next(results))
    assert len(set(result))==len(result)
    found=[data[numbers.index(i)] for i in result]
    assert (not result)==possible(data)
    if result:
        assert not possible(found)
        assert all(possible(found[:k]+found[k+1:]) for k in range(len(found)))
    return result
answers={data:check(data) for data in product(range(8),repeat=4)}
for data in [(3,5,6,7),(3,5,6,1),(3,5,7,1),(0,7,7,7)]:
    assert check(data)==answers[data]
assert next(results,None) is None
print("core105",len(answers)+4)
PY
