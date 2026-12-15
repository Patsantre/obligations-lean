#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPayersCases
open Obligations.Audit Obligations.Audit.BookPayers Obligations.IndependentGuarantee.Variation
def encode (xs : List (RecoveryLine Nat)) (rs : List (Reimbursement Nat)) : String := Id.run do
  let t : Moment := ⟨2,1⟩
  let actual := match creditedCapital xs.reverse rs with
    | .ok n => toString n
    | .error .repaymentAllocation => "x"
    | _ => "other"
  let mut output := actual
  for i in [0,1,2] do
    let mut mask := 0
    for x in List.range 4 do
      for y in List.range (4-x) do
        if test xs rs t i x y then mask := mask + 2^(4*x+y)
    output := output ++ s!" {fixed xs rs t i} {mask}"
  return output
def main (args : List String) : IO Unit := do
  let i := (args.headD "0").toNat!
  let a := i / 4
  let b := i % 4
  for c in List.range 4 do
    for p in List.range 5 do
      for s in List.range 5 do
        for n in List.range 5 do
          let xs : List (RecoveryLine Nat) := [⟨⟨1,0⟩,0,a,a⟩,⟨⟨1,1⟩,1,b,b⟩,⟨⟨1,2⟩,2,c,c⟩,⟨⟨3,1⟩,0,1,1⟩]
          let rs : List (Reimbursement Nat) := [⟨⟨2,1⟩,.principal,none,p/2⟩,⟨⟨4,1⟩,.principal,some 0,n⟩,
            ⟨⟨2,1⟩,.surety,none,s⟩,⟨⟨2,1⟩,.principal,none,p-p/2⟩]
          IO.println (encode xs (if (a+b+c+p+s+n)%2 == 0 then rs else rs.reverse))
LEAN
# Each job covers exactly one (a,b). Reassemble in product order for Python.
export LEAN_PATH=.lake/build/lib
seq 0 15 | xargs -P "${PAYERS_JOBS:-8}" -n1 bash -c '
  lean --run "$0/Grid.lean" "$1" > "$0/out.$1" || { head "$0/out.$1"; exit 1; }
' "$tmp"
for i in {0..15}; do cat "$tmp/out.$i"; done > "$tmp/out"
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
def divide(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]
rows=iter(open(sys.argv[1]))
checked=accepted=many=mixed=partial=0
for a,b,c,p,s,n in product(range(4),range(4),range(4),range(5),range(5),range(5)):
    checked+=1
    opts=[set(),set(),set()]
    # Allocate each receipt independently, before and after the later named transfer.
    for r,q,g in product(divide(p//2),divide(s),divide(p-p//2)):
        paid=[x+y+z for x,y,z in zip(r,q,g)]
        if any(x>y for x,y in zip(paid,(a,b,c))) or paid[0]+n>a+1:
            continue
        for i in range(3): opts[i].add((r[i]+g[i],q[i]))
    expect=[str(p+s+n) if opts[0] else "x"]
    for pairs in opts:
        expect.extend([str(len(pairs)==1).lower(),str(sum(2**(4*x+y) for x,y in pairs))])
    got=next(rows).split()
    assert got==expect,((a,b,c,p,s,n),got,expect)
    accepted+=bool(opts[0])
    many+=any(len(o)>1 for o in opts)
    mixed+=any(len(o)>1 and len({x+y for x,y in o})==1 for o in opts)
    partial+=bool(opts[0]) and any(len(o)==1 for o in opts) and any(len(o)>1 for o in opts)
assert next(rows,None) is None and checked==8000
print("payers8000",checked,accepted,many,mixed,partial)
PY
