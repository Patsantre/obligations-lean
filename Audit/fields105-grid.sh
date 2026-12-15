#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookJointFieldsTests
open Obligations.Audit.BookJointFields
def main (args : List String) : IO Unit := do
  let values := [399,400,449,450,451,500,501]
  let i := (args.headD "0").toNat!
  for a in [values[i / 2]!] do
    for b in (if i % 2 == 0 then values.take 4 else values.drop 4) do
      for c in values do
        for p in flags do
          for q in flags do
            IO.println (trial a b c p q)
LEAN
pids=()
for i in {0..13}; do
  LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" "$i" > "$tmp/out.$i" &
  pids+=("$!")
done
rc=0
for pid in "${pids[@]}"; do wait "$pid" || rc=1; done
cat "$tmp"/out.{0..13} > "$tmp/out"
if ((rc)); then grep -m 4 'error:' "$tmp/out"; exit 1; fi
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
vals=[399,400,449,450,451,500,501]
count=passed=0
for a,b,c,p,q in product(vals,vals,vals,range(4),range(4)):
    ok=any(p==q and a<=v<=b and warn7 and (not warn7 or not warn8)
           and (warn8 if v<c else warn9)
           for v,warn7,warn8,warn9 in product(range(400,501),range(2),range(2),range(2)))
    assert json.loads(next(results))==ok,(a,b,c,p,q)
    count+=1
    passed+=ok
assert next(results,None) is None
print('fields105',count,passed)
PY
