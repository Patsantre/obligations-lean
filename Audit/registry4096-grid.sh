#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLocalGlobalDecision
open Obligations.Audit Obligations.Audit.BookLocalGlobal Obligations.Audit.Paragraphs
def test (a b c : Nat) (p : Paragraph) (n : Nat) : Bool :=
  match p.1 with
  | .notion => a.testBit n
  | .performance => b.testBit n
  | .security => c.testBit n
  | _ => true
def qs : List Paragraph := [⟨.notion,0⟩,⟨.performance,0⟩,⟨.security,0⟩]
def main : IO Unit := do
  let os := List.range 4
  for a in List.range 16 do
    for b in List.range 16 do
      for c in List.range 16 do
        let t := test a b c
        let both := checkPairs qs os t
        let op := checkOp qs os t
        let large := if a == 3 && b == 6 then decideAll os t else both && op
        IO.println s!"{both} {op} {large}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
joint=miss=closed=0
for z in product(range(16),repeat=3):
    a,b,c=z
    pair=bool(a&b and b&c and c&a)
    hit=bool(a&b&c)
    hereditary=all(not all(z[i]&z[j] for i in g for j in g) or
                    any(all(z[i]&(1<<x) for i in g) for x in range(4))
                    for g in ([i for i in range(3) if mask&(1<<i)] for mask in range(8)))
    got=next(rows).split()
    assert got==[str(x).lower() for x in (pair,hereditary,hit)],(z,got)
    joint+=hit
    miss+=pair and not hit
    closed+=hereditary
assert next(rows,None) is None and miss>0 and 0<joint<closed
print('registry4096 4096',joint,'joint',miss,'pairs only',closed,'operator')
PY
